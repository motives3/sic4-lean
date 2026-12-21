import Sic4.AnchorWide
import Sic4.AnchorUpper32
import Sic4.AnchorUpper40
import Sic4.AnchorUpper41
import Sic4.AnchorUpper50

/-! Identification of the four shorter integral tables with the
reference evaluations. The equalities use the full coefficient bounds. -/
namespace Sic4.Anchor.Data
open Correction Wide

set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
set_option Elab.async false

private def hit32 (i : Fin 58) (j : Fin 70) : Prop :=
  Wide.test (X32 i j) (Wide.scaled (block 8 i) (orbitReps j))

private instance (i j) : Decidable (hit32 i j) := by unfold hit32; infer_instance

private theorem hit32_0 : ∀ i, hit32 i 0 := by decide +kernel
private theorem hit32_1 : ∀ i, hit32 i 1 := by decide +kernel
private theorem hit32_2 : ∀ i, hit32 i 2 := by decide +kernel
private theorem hit32_3 : ∀ i, hit32 i 3 := by decide +kernel
private theorem hit32_4 : ∀ i, hit32 i 4 := by decide +kernel
private theorem hit32_5 : ∀ i, hit32 i 5 := by decide +kernel
private theorem hit32_6 : ∀ i, hit32 i 6 := by decide +kernel
private theorem hit32_7 : ∀ i, hit32 i 7 := by decide +kernel
private theorem hit32_8 : ∀ i, hit32 i 8 := by decide +kernel
private theorem hit32_9 : ∀ i, hit32 i 9 := by decide +kernel
private theorem hit32_10 : ∀ i, hit32 i 10 := by decide +kernel
private theorem hit32_11 : ∀ i, hit32 i 11 := by decide +kernel
private theorem hit32_12 : ∀ i, hit32 i 12 := by decide +kernel
private theorem hit32_13 : ∀ i, hit32 i 13 := by decide +kernel
private theorem hit32_14 : ∀ i, hit32 i 14 := by decide +kernel
private theorem hit32_15 : ∀ i, hit32 i 15 := by decide +kernel
private theorem hit32_16 : ∀ i, hit32 i 16 := by decide +kernel
private theorem hit32_17 : ∀ i, hit32 i 17 := by decide +kernel
private theorem hit32_18 : ∀ i, hit32 i 18 := by decide +kernel
private theorem hit32_19 : ∀ i, hit32 i 19 := by decide +kernel
private theorem hit32_20 : ∀ i, hit32 i 20 := by decide +kernel
private theorem hit32_21 : ∀ i, hit32 i 21 := by decide +kernel
private theorem hit32_22 : ∀ i, hit32 i 22 := by decide +kernel
private theorem hit32_23 : ∀ i, hit32 i 23 := by decide +kernel
private theorem hit32_24 : ∀ i, hit32 i 24 := by decide +kernel
private theorem hit32_25 : ∀ i, hit32 i 25 := by decide +kernel
private theorem hit32_26 : ∀ i, hit32 i 26 := by decide +kernel
private theorem hit32_27 : ∀ i, hit32 i 27 := by decide +kernel
private theorem hit32_28 : ∀ i, hit32 i 28 := by decide +kernel
private theorem hit32_29 : ∀ i, hit32 i 29 := by decide +kernel
private theorem hit32_30 : ∀ i, hit32 i 30 := by decide +kernel
private theorem hit32_31 : ∀ i, hit32 i 31 := by decide +kernel
private theorem hit32_32 : ∀ i, hit32 i 32 := by decide +kernel
private theorem hit32_33 : ∀ i, hit32 i 33 := by decide +kernel
private theorem hit32_34 : ∀ i, hit32 i 34 := by decide +kernel
private theorem hit32_35 : ∀ i, hit32 i 35 := by decide +kernel
private theorem hit32_36 : ∀ i, hit32 i 36 := by decide +kernel
private theorem hit32_37 : ∀ i, hit32 i 37 := by decide +kernel
private theorem hit32_38 : ∀ i, hit32 i 38 := by decide +kernel
private theorem hit32_39 : ∀ i, hit32 i 39 := by decide +kernel
private theorem hit32_40 : ∀ i, hit32 i 40 := by decide +kernel
private theorem hit32_41 : ∀ i, hit32 i 41 := by decide +kernel
private theorem hit32_42 : ∀ i, hit32 i 42 := by decide +kernel
private theorem hit32_43 : ∀ i, hit32 i 43 := by decide +kernel
private theorem hit32_44 : ∀ i, hit32 i 44 := by decide +kernel
private theorem hit32_45 : ∀ i, hit32 i 45 := by decide +kernel
private theorem hit32_46 : ∀ i, hit32 i 46 := by decide +kernel
private theorem hit32_47 : ∀ i, hit32 i 47 := by decide +kernel
private theorem hit32_48 : ∀ i, hit32 i 48 := by decide +kernel
private theorem hit32_49 : ∀ i, hit32 i 49 := by decide +kernel
private theorem hit32_50 : ∀ i, hit32 i 50 := by decide +kernel
private theorem hit32_51 : ∀ i, hit32 i 51 := by decide +kernel
private theorem hit32_52 : ∀ i, hit32 i 52 := by decide +kernel
private theorem hit32_53 : ∀ i, hit32 i 53 := by decide +kernel
private theorem hit32_54 : ∀ i, hit32 i 54 := by decide +kernel
private theorem hit32_55 : ∀ i, hit32 i 55 := by decide +kernel
private theorem hit32_56 : ∀ i, hit32 i 56 := by decide +kernel
private theorem hit32_57 : ∀ i, hit32 i 57 := by decide +kernel
private theorem hit32_58 : ∀ i, hit32 i 58 := by decide +kernel
private theorem hit32_59 : ∀ i, hit32 i 59 := by decide +kernel
private theorem hit32_60 : ∀ i, hit32 i 60 := by decide +kernel
private theorem hit32_61 : ∀ i, hit32 i 61 := by decide +kernel
private theorem hit32_62 : ∀ i, hit32 i 62 := by decide +kernel
private theorem hit32_63 : ∀ i, hit32 i 63 := by decide +kernel
private theorem hit32_64 : ∀ i, hit32 i 64 := by decide +kernel
private theorem hit32_65 : ∀ i, hit32 i 65 := by decide +kernel
private theorem hit32_66 : ∀ i, hit32 i 66 := by decide +kernel
private theorem hit32_67 : ∀ i, hit32 i 67 := by decide +kernel
private theorem hit32_68 : ∀ i, hit32 i 68 := by decide +kernel
private theorem hit32_69 : ∀ i, hit32 i 69 := by decide +kernel

theorem rank32 : (parts (reference 8)).rank ≤ 57 := by
  rw [reference_rank]
  apply upper32 (block 8)
  have e : ∀ i j, hit32 i j := by
    intro i j
    fin_cases j
    · exact hit32_0 i
    · exact hit32_1 i
    · exact hit32_2 i
    · exact hit32_3 i
    · exact hit32_4 i
    · exact hit32_5 i
    · exact hit32_6 i
    · exact hit32_7 i
    · exact hit32_8 i
    · exact hit32_9 i
    · exact hit32_10 i
    · exact hit32_11 i
    · exact hit32_12 i
    · exact hit32_13 i
    · exact hit32_14 i
    · exact hit32_15 i
    · exact hit32_16 i
    · exact hit32_17 i
    · exact hit32_18 i
    · exact hit32_19 i
    · exact hit32_20 i
    · exact hit32_21 i
    · exact hit32_22 i
    · exact hit32_23 i
    · exact hit32_24 i
    · exact hit32_25 i
    · exact hit32_26 i
    · exact hit32_27 i
    · exact hit32_28 i
    · exact hit32_29 i
    · exact hit32_30 i
    · exact hit32_31 i
    · exact hit32_32 i
    · exact hit32_33 i
    · exact hit32_34 i
    · exact hit32_35 i
    · exact hit32_36 i
    · exact hit32_37 i
    · exact hit32_38 i
    · exact hit32_39 i
    · exact hit32_40 i
    · exact hit32_41 i
    · exact hit32_42 i
    · exact hit32_43 i
    · exact hit32_44 i
    · exact hit32_45 i
    · exact hit32_46 i
    · exact hit32_47 i
    · exact hit32_48 i
    · exact hit32_49 i
    · exact hit32_50 i
    · exact hit32_51 i
    · exact hit32_52 i
    · exact hit32_53 i
    · exact hit32_54 i
    · exact hit32_55 i
    · exact hit32_56 i
    · exact hit32_57 i
    · exact hit32_58 i
    · exact hit32_59 i
    · exact hit32_60 i
    · exact hit32_61 i
    · exact hit32_62 i
    · exact hit32_63 i
    · exact hit32_64 i
    · exact hit32_65 i
    · exact hit32_66 i
    · exact hit32_67 i
    · exact hit32_68 i
    · exact hit32_69 i
  exact fun i j => recovered 8 i j _ (e i j)

private def hit40 (i : Fin 68) (j : Fin 70) : Prop :=
  Wide.test (X40 i j) (Wide.scaled (block 9 i) (orbitReps j))

private instance (i j) : Decidable (hit40 i j) := by unfold hit40; infer_instance

private theorem hit40_0 : ∀ i, hit40 i 0 := by decide +kernel
private theorem hit40_1 : ∀ i, hit40 i 1 := by decide +kernel
private theorem hit40_2 : ∀ i, hit40 i 2 := by decide +kernel
private theorem hit40_3 : ∀ i, hit40 i 3 := by decide +kernel
private theorem hit40_4 : ∀ i, hit40 i 4 := by decide +kernel
private theorem hit40_5 : ∀ i, hit40 i 5 := by decide +kernel
private theorem hit40_6 : ∀ i, hit40 i 6 := by decide +kernel
private theorem hit40_7 : ∀ i, hit40 i 7 := by decide +kernel
private theorem hit40_8 : ∀ i, hit40 i 8 := by decide +kernel
private theorem hit40_9 : ∀ i, hit40 i 9 := by decide +kernel
private theorem hit40_10 : ∀ i, hit40 i 10 := by decide +kernel
private theorem hit40_11 : ∀ i, hit40 i 11 := by decide +kernel
private theorem hit40_12 : ∀ i, hit40 i 12 := by decide +kernel
private theorem hit40_13 : ∀ i, hit40 i 13 := by decide +kernel
private theorem hit40_14 : ∀ i, hit40 i 14 := by decide +kernel
private theorem hit40_15 : ∀ i, hit40 i 15 := by decide +kernel
private theorem hit40_16 : ∀ i, hit40 i 16 := by decide +kernel
private theorem hit40_17 : ∀ i, hit40 i 17 := by decide +kernel
private theorem hit40_18 : ∀ i, hit40 i 18 := by decide +kernel
private theorem hit40_19 : ∀ i, hit40 i 19 := by decide +kernel
private theorem hit40_20 : ∀ i, hit40 i 20 := by decide +kernel
private theorem hit40_21 : ∀ i, hit40 i 21 := by decide +kernel
private theorem hit40_22 : ∀ i, hit40 i 22 := by decide +kernel
private theorem hit40_23 : ∀ i, hit40 i 23 := by decide +kernel
private theorem hit40_24 : ∀ i, hit40 i 24 := by decide +kernel
private theorem hit40_25 : ∀ i, hit40 i 25 := by decide +kernel
private theorem hit40_26 : ∀ i, hit40 i 26 := by decide +kernel
private theorem hit40_27 : ∀ i, hit40 i 27 := by decide +kernel
private theorem hit40_28 : ∀ i, hit40 i 28 := by decide +kernel
private theorem hit40_29 : ∀ i, hit40 i 29 := by decide +kernel
private theorem hit40_30 : ∀ i, hit40 i 30 := by decide +kernel
private theorem hit40_31 : ∀ i, hit40 i 31 := by decide +kernel
private theorem hit40_32 : ∀ i, hit40 i 32 := by decide +kernel
private theorem hit40_33 : ∀ i, hit40 i 33 := by decide +kernel
private theorem hit40_34 : ∀ i, hit40 i 34 := by decide +kernel
private theorem hit40_35 : ∀ i, hit40 i 35 := by decide +kernel
private theorem hit40_36 : ∀ i, hit40 i 36 := by decide +kernel
private theorem hit40_37 : ∀ i, hit40 i 37 := by decide +kernel
private theorem hit40_38 : ∀ i, hit40 i 38 := by decide +kernel
private theorem hit40_39 : ∀ i, hit40 i 39 := by decide +kernel
private theorem hit40_40 : ∀ i, hit40 i 40 := by decide +kernel
private theorem hit40_41 : ∀ i, hit40 i 41 := by decide +kernel
private theorem hit40_42 : ∀ i, hit40 i 42 := by decide +kernel
private theorem hit40_43 : ∀ i, hit40 i 43 := by decide +kernel
private theorem hit40_44 : ∀ i, hit40 i 44 := by decide +kernel
private theorem hit40_45 : ∀ i, hit40 i 45 := by decide +kernel
private theorem hit40_46 : ∀ i, hit40 i 46 := by decide +kernel
private theorem hit40_47 : ∀ i, hit40 i 47 := by decide +kernel
private theorem hit40_48 : ∀ i, hit40 i 48 := by decide +kernel
private theorem hit40_49 : ∀ i, hit40 i 49 := by decide +kernel
private theorem hit40_50 : ∀ i, hit40 i 50 := by decide +kernel
private theorem hit40_51 : ∀ i, hit40 i 51 := by decide +kernel
private theorem hit40_52 : ∀ i, hit40 i 52 := by decide +kernel
private theorem hit40_53 : ∀ i, hit40 i 53 := by decide +kernel
private theorem hit40_54 : ∀ i, hit40 i 54 := by decide +kernel
private theorem hit40_55 : ∀ i, hit40 i 55 := by decide +kernel
private theorem hit40_56 : ∀ i, hit40 i 56 := by decide +kernel
private theorem hit40_57 : ∀ i, hit40 i 57 := by decide +kernel
private theorem hit40_58 : ∀ i, hit40 i 58 := by decide +kernel
private theorem hit40_59 : ∀ i, hit40 i 59 := by decide +kernel
private theorem hit40_60 : ∀ i, hit40 i 60 := by decide +kernel
private theorem hit40_61 : ∀ i, hit40 i 61 := by decide +kernel
private theorem hit40_62 : ∀ i, hit40 i 62 := by decide +kernel
private theorem hit40_63 : ∀ i, hit40 i 63 := by decide +kernel
private theorem hit40_64 : ∀ i, hit40 i 64 := by decide +kernel
private theorem hit40_65 : ∀ i, hit40 i 65 := by decide +kernel
private theorem hit40_66 : ∀ i, hit40 i 66 := by decide +kernel
private theorem hit40_67 : ∀ i, hit40 i 67 := by decide +kernel
private theorem hit40_68 : ∀ i, hit40 i 68 := by decide +kernel
private theorem hit40_69 : ∀ i, hit40 i 69 := by decide +kernel

theorem rank40 : (parts (reference 9)).rank ≤ 58 := by
  rw [reference_rank]
  apply upper40 (block 9)
  have e : ∀ i j, hit40 i j := by
    intro i j
    fin_cases j
    · exact hit40_0 i
    · exact hit40_1 i
    · exact hit40_2 i
    · exact hit40_3 i
    · exact hit40_4 i
    · exact hit40_5 i
    · exact hit40_6 i
    · exact hit40_7 i
    · exact hit40_8 i
    · exact hit40_9 i
    · exact hit40_10 i
    · exact hit40_11 i
    · exact hit40_12 i
    · exact hit40_13 i
    · exact hit40_14 i
    · exact hit40_15 i
    · exact hit40_16 i
    · exact hit40_17 i
    · exact hit40_18 i
    · exact hit40_19 i
    · exact hit40_20 i
    · exact hit40_21 i
    · exact hit40_22 i
    · exact hit40_23 i
    · exact hit40_24 i
    · exact hit40_25 i
    · exact hit40_26 i
    · exact hit40_27 i
    · exact hit40_28 i
    · exact hit40_29 i
    · exact hit40_30 i
    · exact hit40_31 i
    · exact hit40_32 i
    · exact hit40_33 i
    · exact hit40_34 i
    · exact hit40_35 i
    · exact hit40_36 i
    · exact hit40_37 i
    · exact hit40_38 i
    · exact hit40_39 i
    · exact hit40_40 i
    · exact hit40_41 i
    · exact hit40_42 i
    · exact hit40_43 i
    · exact hit40_44 i
    · exact hit40_45 i
    · exact hit40_46 i
    · exact hit40_47 i
    · exact hit40_48 i
    · exact hit40_49 i
    · exact hit40_50 i
    · exact hit40_51 i
    · exact hit40_52 i
    · exact hit40_53 i
    · exact hit40_54 i
    · exact hit40_55 i
    · exact hit40_56 i
    · exact hit40_57 i
    · exact hit40_58 i
    · exact hit40_59 i
    · exact hit40_60 i
    · exact hit40_61 i
    · exact hit40_62 i
    · exact hit40_63 i
    · exact hit40_64 i
    · exact hit40_65 i
    · exact hit40_66 i
    · exact hit40_67 i
    · exact hit40_68 i
    · exact hit40_69 i
  exact fun i j => recovered 9 i j _ (e i j)

private def hit41 (i : Fin 51) (j : Fin 70) : Prop :=
  Wide.test (X41 i j) (Wide.scaled (block 10 i) (orbitReps j))

private instance (i j) : Decidable (hit41 i j) := by unfold hit41; infer_instance

private theorem hit41_0 : ∀ i, hit41 i 0 := by decide +kernel
private theorem hit41_1 : ∀ i, hit41 i 1 := by decide +kernel
private theorem hit41_2 : ∀ i, hit41 i 2 := by decide +kernel
private theorem hit41_3 : ∀ i, hit41 i 3 := by decide +kernel
private theorem hit41_4 : ∀ i, hit41 i 4 := by decide +kernel
private theorem hit41_5 : ∀ i, hit41 i 5 := by decide +kernel
private theorem hit41_6 : ∀ i, hit41 i 6 := by decide +kernel
private theorem hit41_7 : ∀ i, hit41 i 7 := by decide +kernel
private theorem hit41_8 : ∀ i, hit41 i 8 := by decide +kernel
private theorem hit41_9 : ∀ i, hit41 i 9 := by decide +kernel
private theorem hit41_10 : ∀ i, hit41 i 10 := by decide +kernel
private theorem hit41_11 : ∀ i, hit41 i 11 := by decide +kernel
private theorem hit41_12 : ∀ i, hit41 i 12 := by decide +kernel
private theorem hit41_13 : ∀ i, hit41 i 13 := by decide +kernel
private theorem hit41_14 : ∀ i, hit41 i 14 := by decide +kernel
private theorem hit41_15 : ∀ i, hit41 i 15 := by decide +kernel
private theorem hit41_16 : ∀ i, hit41 i 16 := by decide +kernel
private theorem hit41_17 : ∀ i, hit41 i 17 := by decide +kernel
private theorem hit41_18 : ∀ i, hit41 i 18 := by decide +kernel
private theorem hit41_19 : ∀ i, hit41 i 19 := by decide +kernel
private theorem hit41_20 : ∀ i, hit41 i 20 := by decide +kernel
private theorem hit41_21 : ∀ i, hit41 i 21 := by decide +kernel
private theorem hit41_22 : ∀ i, hit41 i 22 := by decide +kernel
private theorem hit41_23 : ∀ i, hit41 i 23 := by decide +kernel
private theorem hit41_24 : ∀ i, hit41 i 24 := by decide +kernel
private theorem hit41_25 : ∀ i, hit41 i 25 := by decide +kernel
private theorem hit41_26 : ∀ i, hit41 i 26 := by decide +kernel
private theorem hit41_27 : ∀ i, hit41 i 27 := by decide +kernel
private theorem hit41_28 : ∀ i, hit41 i 28 := by decide +kernel
private theorem hit41_29 : ∀ i, hit41 i 29 := by decide +kernel
private theorem hit41_30 : ∀ i, hit41 i 30 := by decide +kernel
private theorem hit41_31 : ∀ i, hit41 i 31 := by decide +kernel
private theorem hit41_32 : ∀ i, hit41 i 32 := by decide +kernel
private theorem hit41_33 : ∀ i, hit41 i 33 := by decide +kernel
private theorem hit41_34 : ∀ i, hit41 i 34 := by decide +kernel
private theorem hit41_35 : ∀ i, hit41 i 35 := by decide +kernel
private theorem hit41_36 : ∀ i, hit41 i 36 := by decide +kernel
private theorem hit41_37 : ∀ i, hit41 i 37 := by decide +kernel
private theorem hit41_38 : ∀ i, hit41 i 38 := by decide +kernel
private theorem hit41_39 : ∀ i, hit41 i 39 := by decide +kernel
private theorem hit41_40 : ∀ i, hit41 i 40 := by decide +kernel
private theorem hit41_41 : ∀ i, hit41 i 41 := by decide +kernel
private theorem hit41_42 : ∀ i, hit41 i 42 := by decide +kernel
private theorem hit41_43 : ∀ i, hit41 i 43 := by decide +kernel
private theorem hit41_44 : ∀ i, hit41 i 44 := by decide +kernel
private theorem hit41_45 : ∀ i, hit41 i 45 := by decide +kernel
private theorem hit41_46 : ∀ i, hit41 i 46 := by decide +kernel
private theorem hit41_47 : ∀ i, hit41 i 47 := by decide +kernel
private theorem hit41_48 : ∀ i, hit41 i 48 := by decide +kernel
private theorem hit41_49 : ∀ i, hit41 i 49 := by decide +kernel
private theorem hit41_50 : ∀ i, hit41 i 50 := by decide +kernel
private theorem hit41_51 : ∀ i, hit41 i 51 := by decide +kernel
private theorem hit41_52 : ∀ i, hit41 i 52 := by decide +kernel
private theorem hit41_53 : ∀ i, hit41 i 53 := by decide +kernel
private theorem hit41_54 : ∀ i, hit41 i 54 := by decide +kernel
private theorem hit41_55 : ∀ i, hit41 i 55 := by decide +kernel
private theorem hit41_56 : ∀ i, hit41 i 56 := by decide +kernel
private theorem hit41_57 : ∀ i, hit41 i 57 := by decide +kernel
private theorem hit41_58 : ∀ i, hit41 i 58 := by decide +kernel
private theorem hit41_59 : ∀ i, hit41 i 59 := by decide +kernel
private theorem hit41_60 : ∀ i, hit41 i 60 := by decide +kernel
private theorem hit41_61 : ∀ i, hit41 i 61 := by decide +kernel
private theorem hit41_62 : ∀ i, hit41 i 62 := by decide +kernel
private theorem hit41_63 : ∀ i, hit41 i 63 := by decide +kernel
private theorem hit41_64 : ∀ i, hit41 i 64 := by decide +kernel
private theorem hit41_65 : ∀ i, hit41 i 65 := by decide +kernel
private theorem hit41_66 : ∀ i, hit41 i 66 := by decide +kernel
private theorem hit41_67 : ∀ i, hit41 i 67 := by decide +kernel
private theorem hit41_68 : ∀ i, hit41 i 68 := by decide +kernel
private theorem hit41_69 : ∀ i, hit41 i 69 := by decide +kernel

theorem rank41 : (parts (reference 10)).rank ≤ 48 := by
  rw [reference_rank]
  apply upper41 (block 10)
  have e : ∀ i j, hit41 i j := by
    intro i j
    fin_cases j
    · exact hit41_0 i
    · exact hit41_1 i
    · exact hit41_2 i
    · exact hit41_3 i
    · exact hit41_4 i
    · exact hit41_5 i
    · exact hit41_6 i
    · exact hit41_7 i
    · exact hit41_8 i
    · exact hit41_9 i
    · exact hit41_10 i
    · exact hit41_11 i
    · exact hit41_12 i
    · exact hit41_13 i
    · exact hit41_14 i
    · exact hit41_15 i
    · exact hit41_16 i
    · exact hit41_17 i
    · exact hit41_18 i
    · exact hit41_19 i
    · exact hit41_20 i
    · exact hit41_21 i
    · exact hit41_22 i
    · exact hit41_23 i
    · exact hit41_24 i
    · exact hit41_25 i
    · exact hit41_26 i
    · exact hit41_27 i
    · exact hit41_28 i
    · exact hit41_29 i
    · exact hit41_30 i
    · exact hit41_31 i
    · exact hit41_32 i
    · exact hit41_33 i
    · exact hit41_34 i
    · exact hit41_35 i
    · exact hit41_36 i
    · exact hit41_37 i
    · exact hit41_38 i
    · exact hit41_39 i
    · exact hit41_40 i
    · exact hit41_41 i
    · exact hit41_42 i
    · exact hit41_43 i
    · exact hit41_44 i
    · exact hit41_45 i
    · exact hit41_46 i
    · exact hit41_47 i
    · exact hit41_48 i
    · exact hit41_49 i
    · exact hit41_50 i
    · exact hit41_51 i
    · exact hit41_52 i
    · exact hit41_53 i
    · exact hit41_54 i
    · exact hit41_55 i
    · exact hit41_56 i
    · exact hit41_57 i
    · exact hit41_58 i
    · exact hit41_59 i
    · exact hit41_60 i
    · exact hit41_61 i
    · exact hit41_62 i
    · exact hit41_63 i
    · exact hit41_64 i
    · exact hit41_65 i
    · exact hit41_66 i
    · exact hit41_67 i
    · exact hit41_68 i
    · exact hit41_69 i
  exact fun i j => recovered 10 i j _ (e i j)

private def hit50 (i : Fin 44) (j : Fin 70) : Prop :=
  Wide.test (X50 i j) (Wide.scaled (block 11 i) (orbitReps j))

private instance (i j) : Decidable (hit50 i j) := by unfold hit50; infer_instance

private theorem hit50_0 : ∀ i, hit50 i 0 := by decide +kernel
private theorem hit50_1 : ∀ i, hit50 i 1 := by decide +kernel
private theorem hit50_2 : ∀ i, hit50 i 2 := by decide +kernel
private theorem hit50_3 : ∀ i, hit50 i 3 := by decide +kernel
private theorem hit50_4 : ∀ i, hit50 i 4 := by decide +kernel
private theorem hit50_5 : ∀ i, hit50 i 5 := by decide +kernel
private theorem hit50_6 : ∀ i, hit50 i 6 := by decide +kernel
private theorem hit50_7 : ∀ i, hit50 i 7 := by decide +kernel
private theorem hit50_8 : ∀ i, hit50 i 8 := by decide +kernel
private theorem hit50_9 : ∀ i, hit50 i 9 := by decide +kernel
private theorem hit50_10 : ∀ i, hit50 i 10 := by decide +kernel
private theorem hit50_11 : ∀ i, hit50 i 11 := by decide +kernel
private theorem hit50_12 : ∀ i, hit50 i 12 := by decide +kernel
private theorem hit50_13 : ∀ i, hit50 i 13 := by decide +kernel
private theorem hit50_14 : ∀ i, hit50 i 14 := by decide +kernel
private theorem hit50_15 : ∀ i, hit50 i 15 := by decide +kernel
private theorem hit50_16 : ∀ i, hit50 i 16 := by decide +kernel
private theorem hit50_17 : ∀ i, hit50 i 17 := by decide +kernel
private theorem hit50_18 : ∀ i, hit50 i 18 := by decide +kernel
private theorem hit50_19 : ∀ i, hit50 i 19 := by decide +kernel
private theorem hit50_20 : ∀ i, hit50 i 20 := by decide +kernel
private theorem hit50_21 : ∀ i, hit50 i 21 := by decide +kernel
private theorem hit50_22 : ∀ i, hit50 i 22 := by decide +kernel
private theorem hit50_23 : ∀ i, hit50 i 23 := by decide +kernel
private theorem hit50_24 : ∀ i, hit50 i 24 := by decide +kernel
private theorem hit50_25 : ∀ i, hit50 i 25 := by decide +kernel
private theorem hit50_26 : ∀ i, hit50 i 26 := by decide +kernel
private theorem hit50_27 : ∀ i, hit50 i 27 := by decide +kernel
private theorem hit50_28 : ∀ i, hit50 i 28 := by decide +kernel
private theorem hit50_29 : ∀ i, hit50 i 29 := by decide +kernel
private theorem hit50_30 : ∀ i, hit50 i 30 := by decide +kernel
private theorem hit50_31 : ∀ i, hit50 i 31 := by decide +kernel
private theorem hit50_32 : ∀ i, hit50 i 32 := by decide +kernel
private theorem hit50_33 : ∀ i, hit50 i 33 := by decide +kernel
private theorem hit50_34 : ∀ i, hit50 i 34 := by decide +kernel
private theorem hit50_35 : ∀ i, hit50 i 35 := by decide +kernel
private theorem hit50_36 : ∀ i, hit50 i 36 := by decide +kernel
private theorem hit50_37 : ∀ i, hit50 i 37 := by decide +kernel
private theorem hit50_38 : ∀ i, hit50 i 38 := by decide +kernel
private theorem hit50_39 : ∀ i, hit50 i 39 := by decide +kernel
private theorem hit50_40 : ∀ i, hit50 i 40 := by decide +kernel
private theorem hit50_41 : ∀ i, hit50 i 41 := by decide +kernel
private theorem hit50_42 : ∀ i, hit50 i 42 := by decide +kernel
private theorem hit50_43 : ∀ i, hit50 i 43 := by decide +kernel
private theorem hit50_44 : ∀ i, hit50 i 44 := by decide +kernel
private theorem hit50_45 : ∀ i, hit50 i 45 := by decide +kernel
private theorem hit50_46 : ∀ i, hit50 i 46 := by decide +kernel
private theorem hit50_47 : ∀ i, hit50 i 47 := by decide +kernel
private theorem hit50_48 : ∀ i, hit50 i 48 := by decide +kernel
private theorem hit50_49 : ∀ i, hit50 i 49 := by decide +kernel
private theorem hit50_50 : ∀ i, hit50 i 50 := by decide +kernel
private theorem hit50_51 : ∀ i, hit50 i 51 := by decide +kernel
private theorem hit50_52 : ∀ i, hit50 i 52 := by decide +kernel
private theorem hit50_53 : ∀ i, hit50 i 53 := by decide +kernel
private theorem hit50_54 : ∀ i, hit50 i 54 := by decide +kernel
private theorem hit50_55 : ∀ i, hit50 i 55 := by decide +kernel
private theorem hit50_56 : ∀ i, hit50 i 56 := by decide +kernel
private theorem hit50_57 : ∀ i, hit50 i 57 := by decide +kernel
private theorem hit50_58 : ∀ i, hit50 i 58 := by decide +kernel
private theorem hit50_59 : ∀ i, hit50 i 59 := by decide +kernel
private theorem hit50_60 : ∀ i, hit50 i 60 := by decide +kernel
private theorem hit50_61 : ∀ i, hit50 i 61 := by decide +kernel
private theorem hit50_62 : ∀ i, hit50 i 62 := by decide +kernel
private theorem hit50_63 : ∀ i, hit50 i 63 := by decide +kernel
private theorem hit50_64 : ∀ i, hit50 i 64 := by decide +kernel
private theorem hit50_65 : ∀ i, hit50 i 65 := by decide +kernel
private theorem hit50_66 : ∀ i, hit50 i 66 := by decide +kernel
private theorem hit50_67 : ∀ i, hit50 i 67 := by decide +kernel
private theorem hit50_68 : ∀ i, hit50 i 68 := by decide +kernel
private theorem hit50_69 : ∀ i, hit50 i 69 := by decide +kernel

theorem rank50 : (parts (reference 11)).rank ≤ 40 := by
  rw [reference_rank]
  apply upper50 (block 11)
  have e : ∀ i j, hit50 i j := by
    intro i j
    fin_cases j
    · exact hit50_0 i
    · exact hit50_1 i
    · exact hit50_2 i
    · exact hit50_3 i
    · exact hit50_4 i
    · exact hit50_5 i
    · exact hit50_6 i
    · exact hit50_7 i
    · exact hit50_8 i
    · exact hit50_9 i
    · exact hit50_10 i
    · exact hit50_11 i
    · exact hit50_12 i
    · exact hit50_13 i
    · exact hit50_14 i
    · exact hit50_15 i
    · exact hit50_16 i
    · exact hit50_17 i
    · exact hit50_18 i
    · exact hit50_19 i
    · exact hit50_20 i
    · exact hit50_21 i
    · exact hit50_22 i
    · exact hit50_23 i
    · exact hit50_24 i
    · exact hit50_25 i
    · exact hit50_26 i
    · exact hit50_27 i
    · exact hit50_28 i
    · exact hit50_29 i
    · exact hit50_30 i
    · exact hit50_31 i
    · exact hit50_32 i
    · exact hit50_33 i
    · exact hit50_34 i
    · exact hit50_35 i
    · exact hit50_36 i
    · exact hit50_37 i
    · exact hit50_38 i
    · exact hit50_39 i
    · exact hit50_40 i
    · exact hit50_41 i
    · exact hit50_42 i
    · exact hit50_43 i
    · exact hit50_44 i
    · exact hit50_45 i
    · exact hit50_46 i
    · exact hit50_47 i
    · exact hit50_48 i
    · exact hit50_49 i
    · exact hit50_50 i
    · exact hit50_51 i
    · exact hit50_52 i
    · exact hit50_53 i
    · exact hit50_54 i
    · exact hit50_55 i
    · exact hit50_56 i
    · exact hit50_57 i
    · exact hit50_58 i
    · exact hit50_59 i
    · exact hit50_60 i
    · exact hit50_61 i
    · exact hit50_62 i
    · exact hit50_63 i
    · exact hit50_64 i
    · exact hit50_65 i
    · exact hit50_66 i
    · exact hit50_67 i
    · exact hit50_68 i
    · exact hit50_69 i
  exact fun i j => recovered 11 i j _ (e i j)

end Sic4.Anchor.Data
