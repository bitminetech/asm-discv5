import ImportedProofs.Discv5HandleMessage.RISCV64ParserABI

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Rlp.Reference (itemAt)
variable {outcome : Decision} {v : Address}

private theorem rejected (bad : v.toNat ≠ 0) : decodeFailedTarget v = 95 := by
  have nz : v ≠ 0#64 := by intro eq; rw [eq] at bad; contradiction
  simp [decodeFailedTarget,decodeFailedJump,nz]

/-- A malformed encoding returns immediately. A scalar reads only the two
    root words. Only a list reaches the first-field lookup. -/
theorem decide_root (region : RegionReady p s base stop)
    (here : s.regs.get? .PC = some (sitePC base 45))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (arg : s.regs.get? .x10 = some v)
    (decoded : Envelope l (ramView p s) body tag v.toNat outcome)
    (off : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (OnPong.header l+8#64))
    (word : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (row l 0)) :
    ∃ t xs, BodyReplay base stop s xs t ∧ xs.length ≤ 10 ∧
      Kept s t ∧ t.mem = s.mem ∧
      (t = (decodeFailedState base v s) ∨ t = rootState base l 1#64 (decodeFailedState base v s) ∨
        t = rootState base l 2#64 (decodeFailedState base v s)) ∧
      ((t.regs.get? .PC = some (sitePC base 95) ∧
        ((outcome = .malformed ∧ xs = decodeFailedTrace base) ∨
         (outcome = .nonList ∧ xs = decodeFailedTrace base ++ rootTrace base l))) ∨
       (t.regs.get? .PC = some (sitePC base 54) ∧ t.regs.get? .x26 = some l.scratch.base ∧
          xs = decodeFailedTrace base ++ rootTrace base l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (ramView p t) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (ramView p t) body tag fields outcome)) := by
  obtain ⟨test,keep⟩ := decodeFailed_run region here arg
  let u := decodeFailedState base v s
  have after : u.regs.get? .PC = some (sitePC base (decodeFailedTarget v)) := read_put _ _ _
  have reg : RegionReady p u base stop := fun t k e => region t (keep.trans k) e
  have work' : u.regs.get? .x26 = some l.scratch.base := by
    simp (disch := decide) only [u,decodeFailedState,branchState,read_put_other,work]
  have bytes : ramView p u = ramView p s := by rfl
  cases decoded with
  | malformed bad =>
    rw [rejected bad] at after
    exact ⟨_,_,test,by change 1 ≤ 10; decide,keep,rfl,.inl rfl,.inl ⟨after,.inl ⟨rfl,rfl⟩⟩⟩
  | scalar rs success parsed data kind =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 46 := by rw [eq]; rfl
    rw [good] at after
    have header := data.root_words.1
    rw [← bytes] at header kind
    obtain ⟨check,k,endPC⟩ := root_run reg after work' header kind
      (fun t h e => off t (keep.trans h) e) (fun t h e => word t (keep.trans h) e)
    have target : scalarRootTarget 1#64 = 95 := by rfl
    rw [target] at endPC
    exact ⟨_,_,test.append check,by change 9 ≤ 10; decide,keep.trans k,rfl,.inr (.inl rfl),.inl ⟨endPC,.inr ⟨rfl,rfl⟩⟩⟩
  | list rs fields outcome success parsed data kind root path =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 46 := by rw [eq]; rfl
    rw [good] at after
    have header := data.root_words.1
    rw [← bytes] at header kind
    obtain ⟨check,k,endPC⟩ := root_run reg after work' header kind
      (fun t h e => off t (keep.trans h) e) (fun t h e => word t (keep.trans h) e)
    have target : scalarRootTarget 2#64 = 54 := by rfl
    rw [target] at endPC
    refine ⟨_,_,test.append check,by change 9 ≤ 10; decide,keep.trans k,rfl,
      .inr (.inr rfl),.inr ⟨endPC,?_,rfl,rs,fields,parsed,data,root,path⟩⟩
    simp (disch := decide) only [rootState,scalarRootState,branchState,read_put_other,rootKindState,
      rootBaseState,rootOffsetState,tableBaseState,advance_other,work']

end Discv5.HandleMessage.RISCV64
