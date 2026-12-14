# 取り込んだ ETR → ETR-INV の数学部分（ArtGallery）

このディレクトリの Lean ファイルは [RBarish-UTokyo/ArtGalleryProblem-ExistsR-Lean4](https://github.com/RBarish-UTokyo/ArtGalleryProblem-ExistsR-Lean4)
（commit 7bfe29c、2026-10-27）からの写しである。ライセンスは Apache License 2.0（同梱の [LICENSE](LICENSE)）。
元は Abrahamsen–Adamaszek–Miltzow, *The Art Gallery Problem is ∃ℝ-complete*（J. ACM 69(1), 2021）の形式化で、
その §3 の ETR → ETR-INV の帰着を含む。

## 取り込んだ範囲

平行移動・面積の困難性の出発点 ETR-INV の ∃ℝ 困難性（`Reduces etr etrInv`）を外部の仮定から外すため、
帰着の数学部分だけ（14 モジュール、約 3,300 行）を写した。

- `ArtGallery.ETR.Reduction` の `etrToINV`：論理式 → ETR^{1,+,·} の方程式系 → 2 乗の繰り返しで縮小 → ETR-INV。
  `etrToINV_iff`（充足可能性の同値）と `etrToINV_sound`（解の対応 y i = ε x i + 7/8）。
- `ArtGallery.ETR.Ball` の `ball_bound`：解をもつ方程式系は座標が 2^(2^(8(n+m+2))) 以下の解をもつ。
  原典が Schaefer–Štefankovič から引用する評価（実代数幾何）を、摂動・臨界点・特性多項式・Cauchy の根の評価による
  初等的な証明で置き換えている。
- `ArtGallery.Spec`：元の `ArtGallery/Spec.lean` のうち `ETR.Term`・`ETR.Formula`・`ETRINV.Constraint` とその意味だけ。

元の計算モデル（独自の単テープ TM、`Complexity.Machine`）と多項式時間性の証明（`ArtGallery/PTime/`）は写していない。
こちらの `Reduces` は Mathlib の TM2 で述べるので、多項式時間性はこちらで別に示す。

## 変更点

元は Lean・Mathlib v4.35.0-rc2 向け。この repository の v4.32.2 に合わせて次を変えた。全ファイルの先頭に注記を入れた。

- Lean の module system の構文を外した：`module` を削除、`public import` → `import`、`@[expose] public section` → `section`。
- `ArtGallery.Spec` を上記の定義だけに縮めた（符号化・言語・多角形の定義を削除）。
- v4.32.2 の推移的 import に無いタクティク・補題のため、`ETR/Gate` と `ETR/Ball/Norm` に Mathlib の import
  （`Tactic.Ring`・`Linarith`・`Positivity`・`FieldSimp`・`GCongr`、`Data.Fintype.BigOperators`）を足した。
- v4.32.2 に無い補題名を置き換えた：`ite_eq_left` → `if_pos`、`ite_eq_right` → `if_neg`。
  `Finset.prod_le_prod`（v4.32.2 では非負性の仮定が要る）→ `Finset.prod_le_prod'`（`Ball/Norm`）。
- `Ball/Analysis` の 2 か所で、`convert … using 1` が v4.32.2 では型クラスのゴールを残すため、
  `HasDerivAt.congr_deriv` に直した。
- `-DwarningAsError` の検査のため、全ファイルに `set_option linter.dupNamespace false` を足した。
- `ETR/Reduction` の末尾に `#print axioms` を足した。

検査は [check.sh](../check.sh) の既定列に含まれる。
