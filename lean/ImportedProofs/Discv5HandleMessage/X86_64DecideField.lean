import ImportedProofs.Discv5HandleMessage.X86_64CheckField

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 620000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open EthLib.Serialization.Rlp (Item)
variable {fields : List Item} {outcome : Decision}

def fieldTrace (base q : Address) :=
  kindTrace base q ++ checkSizeTrace base q

private theorem long_choice (w : Address) (long : 8 < w.toNat) :
    longIdTarget w = 71 := by simp [longIdTarget,longIdJump,long]

private theorem short_choice (w : Address) (short : w.toNat ≤ 8) :
    longIdTarget w = 44 := by simp [longIdTarget,longIdJump,Nat.not_lt.mpr short]

theorem decide_field (entry : SaveEntry initial) (cur : Cursor initial 36 s)
    (result : s.regs.rax = (firstField l fields))
    (choice : FieldPath l (byteView s.mem) body tag fields outcome)
    (valid : canonical (sitePC initial.rip 71) = true) :
    ∃ t xs, Replay initial.rip (continuation initial) s xs t ∧ xs.length ≤ 8 ∧
      t.mem = s.mem ∧
      (t = missingIdState initial.rip (firstField l fields) s ∨ t = kindState initial.rip (firstField l fields) 2#64 s ∨
        t = checkSizeState initial.rip (OnPong.width (byteView s.mem) (firstField l fields))
          (kindState initial.rip (firstField l fields) 1#64 s)) ∧
      ((Cursor initial 71 t ∧
        ((outcome = .missing ∧ xs = missingIdTrace initial.rip) ∨
         (outcome = .nested ∧ xs = kindTrace initial.rip (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace initial.rip (firstField l fields)))) ∨
       (Cursor initial 44 t ∧ xs = fieldTrace initial.rip (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (byteView t.mem) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          t.regs.r14 = (firstField l fields) ∧
          t.regs.rbp = BitVec.ofNat 64 id.size)) := by
  cases choice with
  | missing empty =>
    obtain ⟨test,pc⟩ := missingId_run entry cur result valid
    have loc : missingIdTarget (firstField l []) = 71 := by rw [empty]; rfl
    rw [loc] at pc
    exact ⟨_,_,test,by change 2 ≤ 8; decide,rfl,.inl rfl,.inl ⟨pc,.inl ⟨rfl,rfl⟩⟩⟩
  | nested ys rest present kind =>
    obtain ⟨run,pc⟩ := present_field entry cur result present kind valid
    rw [show nestedIdTarget 2#64 = 71 from rfl] at pc
    have frame := (kind_facts initial.rip (firstField l (.list ys :: rest)) 2#64 s result).1
    exact ⟨_,_,run,by change 5 ≤ 8; decide,frame,.inr (.inl rfl),.inl ⟨pc,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
  | oversized id rest present data long =>
    obtain ⟨t,run,pc,frame,_,_,state⟩ :=
      byte_field (w := OnPong.width (byteView s.mem) (firstField l (.bytes id :: rest)))
        entry cur result present data.kind rfl valid
    rw [long_choice _ long] at pc
    exact ⟨t,_,run,by change 8 ≤ 8; decide,frame,.inr (.inr state),.inl ⟨pc,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  | copy id rest present data short =>
    obtain ⟨t,run,pc,frame,q,len,state⟩ :=
      byte_field (w := OnPong.width (byteView s.mem) (firstField l (.bytes id :: rest)))
        entry cur result present data.kind rfl valid
    rw [short_choice _ short] at pc
    rw [data.size] at len
    rw [data.length] at short
    refine ⟨t,_,run,by change 8 ≤ 8; decide,frame,.inr (.inr state),
      .inr ⟨pc,rfl,id,rest,rfl,rfl,?_,short,q,len⟩⟩
    rw [frame]
    exact data

end Discv5.HandleMessage.X86_64
