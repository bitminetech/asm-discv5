import Proofs.Discv5SessionPutRISCV64WriteContext

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

theorem output_offset_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (fit : i < 112) :
    (SelectedAddress p s + BitVec.ofNat 64 i).toNat = (SelectedAddress p s).toNat + i := by
  have bound := output_valid entry
  change (SelectedAddress p s).toNat + 112 ≤ 2^64 at bound
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (SelectedAddress p s).toNat + i < 2^64 by omega)]

theorem slot_bytes_separate {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j : Nat} (iFit : i < 112) (jFit : j < 112) (distinct : i ≠ j) :
    p.physical (SelectedAddress p s + BitVec.ofNat 64 i) ≠
      p.physical (SelectedAddress p s + BitVec.ofNat 64 j) := by
  intro same
  have all := output_field entry (offset := 0) (width := 112) (by decide)
  have contains (k : Nat) (hk : k < 112) : (outputSlot p s).Contains (SelectedAddress p s + BitVec.ofNat 64 k) :=
    by simpa only [BitVec.add_zero] using all k hk
  have eq := entry.platform.distinct _ _ (.inl (contains i iFit)) (.inl (contains j jFit)) same
  have nat := congrArg BitVec.toNat eq
  rw [output_offset_nat entry i iFit, output_offset_nat entry j jFit] at nat
  exact distinct (by omega)

theorem copy_out_eq (p : Placement) (s : Machine) (ep : Bool) (i : Nat) :
    copyOutput p s ep + BitVec.ofNat 64 i =
      SelectedAddress p s + BitVec.ofNat 64 (copyOffset ep + i) := by
  rw [copyOutput, BitVec.add_assoc, ← BitVec.ofNat_add]

structure InputsCopied (p : Placement) (s : Machine) (base : Address) (u : Machine) : Prop where
  cursor : Cursor p s base 43 u
  context : WriteContext p s base u
  bytes : ∀ ep i, i < 32 → (view p u).byteAt (copyOutput p s ep + BitVec.ofNat 64 i) =
    (view p s).byteAt (copySource s ep + BitVec.ofNat 64 i)

def copiesTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  setupCopyTrace base false ++ copyCallTrace p s base false ++ setupCopyTrace base true ++ copyCallTrace p s base true

theorem copy_inputs {p : Placement} {s u : Machine} {base : Address} (entry : Entry p s base)
    (cursor : Cursor p s base 35 u) (ctx : WriteContext p s base u) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 460 ∧ GrantedTrace p s base trace ∧ trace = copiesTrace p s base ∧ InputsCopied p s base v := by
  obtain ⟨call1, args1, prepare1, prepCount1, argsGrant1, argsEq1, ready1, ctx1, _⟩ := setup_copy entry false cursor ctx
  obtain ⟨back1, code1, run1, callCount1, copyGrant1, copyEq1, done1⟩ := invoke_copy entry ready1
  have kept1 := ctx1.afterCopy entry done1
  obtain ⟨call2, args2, prepare2, prepCount2, argsGrant2, argsEq2, ready2, ctx2, mem2⟩ := setup_copy entry true done1.cursor kept1
  obtain ⟨back2, code2, run2, callCount2, copyGrant2, copyEq2, done2⟩ := invoke_copy entry ready2
  refine ⟨back2, _, prepare1.append (run1.append (prepare2.append run2)), ?_,
    argsGrant1.append (copyGrant1.append (argsGrant2.append copyGrant2)), ?_,
    done2.cursor, ctx2.afterCopy entry done2, ?_⟩
  · simp only [List.length_append]; omega
  · simp only [copiesTrace, argsEq1, copyEq1, argsEq2, copyEq2, List.append_assoc]
  · intro ep i hi
    cases ep
    · have apart : ¬CopyPhysical p s true (p.physical (copyOutput p s false + BitVec.ofNat 64 i)) := by
        intro h
        obtain ⟨k, hk, alias⟩ := h
        rw [copy_out_eq, copy_out_eq] at alias
        change p.physical (SelectedAddress p s + BitVec.ofNat 64 (32 + k)) =
          p.physical (SelectedAddress p s + BitVec.ofNat 64 (0 + i)) at alias
        exact slot_bytes_separate entry (by omega) (by omega) (by omega) alias
      have kept := done2.outside _ apart
      have same := (view_byte_from_memory p call2 back2 _ kept).trans
        (view_byte_from_memory p back1 call2 _ (congrArg (fun m => m[(p.physical (copyOutput p s false +
          BitVec.ofNat 64 i)).toNat]?) mem2))
      exact same.trans (done1.bytes i hi)
    · exact done2.bytes i hi

end Discv5.SessionPut.RISCV64
