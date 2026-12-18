import ImportedProofs.Discv5HandleMessage.ARM64CheckField

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 620000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open EthLib.Serialization.Rlp (Item)
variable {fields : List Item} {outcome : Decision}

def fieldTrace (base q : Address) :=
  kindTrace base q ++ checkSizeTrace base q

private theorem long_choice (w : Address) (long : 8 < w.toNat) :
    longIdTarget w = 82 := by simp [longIdTarget,longIdJump,long]

private theorem short_choice (w : Address) (short : w.toNat ≤ 8) :
    longIdTarget w = 53 := by simp [longIdTarget,longIdJump,Nat.not_lt.mpr short]

theorem decide_field (entry : SaveEntry initial) (cur : Cursor initial 45 s)
    (result : s.readReg64 (.gpr 0) = (firstField l fields))
    (choice : FieldPath l s.mem body tag fields outcome)
    (read : (firstField l fields) ≠ 0#64 → s.mem.canRead (firstField l fields) 8 = true)
    (size : (firstField l fields) ≠ 0#64 → s.mem.canRead ((firstField l fields)+16#64) 8 = true) :
    ∃ t xs, Replay initial.pc (continuation initial) s xs t ∧ xs.length ≤ 8 ∧
      t.mem = s.mem ∧
      (t = missingIdState initial.pc (firstField l fields) s ∨ t = kindState initial.pc (firstField l fields) 2#64 s ∨
        t = checkSizeState initial.pc (OnPong.width s.mem (firstField l fields))
          (kindState initial.pc (firstField l fields) 1#64 s)) ∧
      ((Cursor initial 82 t ∧
        ((outcome = .missing ∧ xs = missingIdTrace initial.pc) ∨
         (outcome = .nested ∧ xs = kindTrace initial.pc (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace initial.pc (firstField l fields)))) ∨
       (Cursor initial 53 t ∧ xs = fieldTrace initial.pc (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l t.mem (firstField l fields) body id ∧ id.size ≤ 8 ∧
          t.readReg64 (.gpr 23) = (firstField l fields) ∧
          t.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)) := by
  cases choice with
  | missing empty =>
    obtain ⟨test,pc⟩ := missingId_run entry cur result
    have loc : missingIdTarget (firstField l []) = 82 := by rw [empty]; rfl
    rw [loc] at pc
    exact ⟨_,_,test,by change 1 ≤ 8; decide,rfl,.inl rfl,.inl ⟨pc,.inl ⟨rfl,rfl⟩⟩⟩
  | nested ys rest present kind =>
    obtain ⟨run,pc⟩ := present_field entry cur result present kind (read present)
    rw [show nestedIdTarget 2#64 = 82 from rfl] at pc
    have frame := (kind_facts initial.pc (firstField l (.list ys :: rest)) 2#64 s result).1
    exact ⟨_,_,run,by change 5 ≤ 8; decide,frame,.inr (.inl rfl),.inl ⟨pc,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
  | oversized id rest present data long =>
    obtain ⟨t,run,pc,frame,_,_,state⟩ :=
      byte_field (w := OnPong.width s.mem (firstField l (.bytes id :: rest)))
        entry cur result present data.kind rfl (read present) (size present)
    rw [long_choice _ long] at pc
    exact ⟨t,_,run,by change 8 ≤ 8; decide,frame,.inr (.inr state),.inl ⟨pc,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  | copy id rest present data short =>
    obtain ⟨t,run,pc,frame,q,len,state⟩ :=
      byte_field (w := OnPong.width s.mem (firstField l (.bytes id :: rest)))
        entry cur result present data.kind rfl (read present) (size present)
    rw [short_choice _ short] at pc
    rw [data.size] at len
    rw [data.length] at short
    refine ⟨t,_,run,by change 8 ≤ 8; decide,frame,.inr (.inr state),
      .inr ⟨pc,rfl,id,rest,rfl,rfl,?_,short,q,len⟩⟩
    rw [frame]
    exact data

end Discv5.HandleMessage.ARM64
