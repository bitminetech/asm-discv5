import ImportedProofs.Discv5OnHandshake.X86_64SignatureReads

namespace Discv5.IDVerify.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation)
open MessageDecrypt.X86_64 (noPeer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a b : Authority} {o p : BorrowScope} {base stop : Val} {s t u : Cpu}
  {m n i j : Nat} {layout : LinkLayout} {part : Piece} {xs ys : List InstructionObservation}
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1Verify.X86_64 (FullRoutine fullFamily routineOffset image_address
  image_fits RegisterFlags)

open private linked_pc linked_fetch_pc from Proofs.Discv5IDVerifyX86FirstReturn

theorem resume_inside
    (path : LinkedSchedule (family base layout) a (noPeer o) m s (returnTrace s) t) :
    ImagePC base 181 s.rip := by
  have nonempty : (returnTrace s).length ≠ 0 := by
    simp only [returnTrace,statusTrace,List.length_append,
      Crypto.P256.PointLoad.X86_64.parent_trace_length]
    have h : statusBranch.length = 2 := by decide +kernel
    omega
  have first : ∃ e ∈ returnTrace s, e.1 = s.rip := by
    generalize eq : returnTrace s = es at *
    cases path with
    | nil => exact (nonempty rfl).elim
    | step => exact ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨e,member,pc⟩ := first
  obtain ⟨_,h⟩ := linked_pc path e member
  have size : byteLength (chunks layout) = 181 := by cases layout <;> decide +kernel
  rw [← pc,← size]
  exact h

theorem child_separate {pc : Val}
    (small : ImagePC base 181 pc)
    (large : ImagePC (base + BitVec.ofInt 64 (verifyOffset layout)) 0x1998 pc) : False := by
  obtain ⟨v,hv,here⟩ := small
  obtain ⟨w,hw,there⟩ := large
  have off := (BitVec.add_right_inj base).mp (here.symm.trans (there.trans (BitVec.add_assoc _ _ _)))
  have diff := congrArg BitVec.toNat (show BitVec.ofNat 64 v - BitVec.ofNat 64 w =
      BitVec.ofInt 64 (verifyOffset layout) by rw [off,BitVec.add_sub_cancel])
  have vv : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ww : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub,vv,ww] at diff
  cases layout <;> simp only [verifyOffset,BitVec.toNat_ofInt] at diff <;> omega

theorem outside_child {inst : Instr} {r : FullRoutine}
    (small : ImagePC base 181 s.rip)
    (found : let f := fullFamily (base + BitVec.ofInt 64 (verifyOffset layout))
      fetch (f.decoder r) (f.bytes r) (f.address r) s = some inst) : False := by
  have hit := linked_fetch_pc (s := s) found
  obtain ⟨pos,fit,pc⟩ := hit
  have cap := image_fits (base + BitVec.ofInt 64 (verifyOffset layout)) r
  rw [image_address,BitVec.add_assoc,← BitVec.ofNat_add] at pc
  exact child_separate (layout := layout) small ⟨routineOffset r + pos,by omega,pc⟩

end Discv5.IDVerify.X86_64
