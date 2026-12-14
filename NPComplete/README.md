# 取り込んだ Cook–Levin の核（NPComplete）

このディレクトリの Lean ファイルは [starpos/lean-np-complete](https://github.com/starpos/lean-np-complete) の
v0.9.0（commit 72a959c）からの写しである。ライセンスは Apache License 2.0（同梱の [LICENSE](LICENSE)）。

## 取り込んだ範囲

平行移動・周長の NP^PosSLP 困難性（`lower`）では、任意の多項式時間の検証器を線形制約へ写す必要がある。
そのために次の 2 つの依存閉包（69 モジュール、約 1.8 万行）だけを写した。

- `NPComplete.CookLevin.Machines.TM2to0` の `TM2ComputableInPolyTime.toTM0`：Mathlib の TM2 で多項式時間に計算される
  真偽値関数を、多項式時間の TM0 に移す。
- `NPComplete.CookLevin.Tableau.Forward`：TM0 の計算表（tableau）の CNF と、その充足可能性と計算の対応。
  特に `tableauMachineWithInit_sat_of_run` と `machineOutputs_of_prefixInitClauses_sat`。

RAM・BoundedWhile による CNF 生成器の計算可能性の証明は写していない（TM0 の計算可能性で述べられており、
こちらの `Reduces` は TM2 で述べるため）。生成器の多項式時間性はこちらで別に示す。

## 変更点

元は Lean・Mathlib v4.36.0 向け。この repository の v4.32.2 に合わせて次を変えた。変えたファイルには先頭に注記を入れた。

- v4.32.2 の core に無い補題名を置き換えた：`ite_eq_left`→`if_pos`、`ite_eq_right`→`if_neg`、
  `dite_eq_right`→`dif_neg`。
- `Nat.strong_induction_on` の場合名を `ind` から v4.32.2 の `h` に戻した（`Recode/EncRun`、`Recode/DecList/Blocks`）。
- `convert` が v4.32.2 では閉じない算術・長さのゴールを閉じる 1 行を足した
  （`Recode/EncRun`、`Recode/DecList/Output`、`Recode/Sim/CleanMicrosteps`）。
- `Machines/TM2to1/PackSim` の 2 か所で、`convert` 後のゴールの形の違いに合わせて `simp [hp]` に直した。
- `Machines/TM1to0/Package` の `FinTM0` に `set_option linter.checkUnivs false in` を付けた（v4.32.2 の linter 警告を、
  `-DwarningAsError` の検査で止めないため）。

検査は [check.sh](../check.sh) の既定列に含まれ、`sorry` と独自公理が無いことは使う側のモジュールの
`#print axioms` で確かめる。
