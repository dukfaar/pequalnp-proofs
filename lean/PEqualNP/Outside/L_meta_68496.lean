import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68496_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [11, 19]⟩, ⟨.or, [13, 20]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [4, 23]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [19, 27]⟩, ⟨.or, [26, 28]⟩], 29⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_68496_aux

theorem PEqualNP.Outside.L_meta_68496 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57835283995 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68496_aux.witness, PEqualNP.Outside.L_meta_68496_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
