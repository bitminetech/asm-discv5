import ImportedProofs.Discv5HandleMessage.ARM64ParserABI

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Rlp.Reference (itemAt)
variable {outcome : Decision} {v : Address}

private theorem rejected (bad : v.toNat ≠ 0) : decodeFailedTarget v = 82 := by
  have nz : v ≠ 0#64 := by intro eq; rw [eq] at bad; contradiction
  simp [decodeFailedTarget,decodeFailedJump,nz]

/-- A malformed encoding returns immediately. A scalar reads only the two
    root words. Only a list reaches the first-field lookup. -/
theorem decide_root (entry : SaveEntry initial)
    (here : Cursor initial 34 s)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (arg : s.readReg64 (.gpr 0) = v)
    (decoded : Envelope l s.mem body tag v.toNat outcome)
    (off : s.mem.canRead (OnPong.header l + 8#64) 8 = true)
    (word : s.mem.canRead (row l 0) 8 = true) :
    ∃ t xs, Replay initial.pc (continuation initial) s xs t ∧ xs.length ≤ 10 ∧
      t.mem = s.mem ∧
      (t = (decodeFailedState initial.pc v s) ∨ t = rootState initial.pc 1#64 (decodeFailedState initial.pc v s) ∨
        t = rootState initial.pc 2#64 (decodeFailedState initial.pc v s)) ∧
      ((Cursor initial 82 t ∧
        ((outcome = .malformed ∧ xs = decodeFailedTrace initial.pc) ∨
         (outcome = .nonList ∧ xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l))) ∨
       (Cursor initial 42 t ∧ t.readReg64 (.gpr 28) = l.scratch.base ∧
          xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l t.mem rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l t.mem body tag fields outcome)) := by
  obtain ⟨test,after⟩ := decodeFailed_run entry here arg
  cases decoded with
  | malformed bad =>
    rw [rejected bad] at after
    exact ⟨_,_,test,by change 1 ≤ 10; decide,rfl,.inl rfl,.inl ⟨after,.inl ⟨rfl,rfl⟩⟩⟩
  | scalar rs success parsed data kind =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 35 := by rw [eq]; rfl
    rw [good] at after
    obtain ⟨check,endPC⟩ := root_run (l := l) (kind := 1#64) entry after work data.root_words.1 kind off word
    have target : scalarRootTarget 1#64 = 82 := by rfl
    rw [target] at endPC
    exact ⟨_,_,test.append check,by change 8 ≤ 10; decide,rfl,.inr (.inl rfl),.inl ⟨endPC,.inr ⟨rfl,rfl⟩⟩⟩
  | list rs fields outcome success parsed data kind root path =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 35 := by rw [eq]; rfl
    rw [good] at after
    obtain ⟨check,endPC⟩ := root_run (l := l) (kind := 2#64) entry after work data.root_words.1 kind off word
    have target : scalarRootTarget 2#64 = 42 := by rfl
    rw [target] at endPC
    refine ⟨_,_,test.append check,by change 8 ≤ 10; decide,rfl,
      .inr (.inr rfl),.inr ⟨endPC,?_,rfl,rs,fields,parsed,data,root,path⟩⟩
    exact work

end Discv5.HandleMessage.ARM64
