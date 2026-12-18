import ImportedProofs.Discv5HandleMessage.X86_64ParserABI

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 300000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Rlp.Reference (itemAt)
variable {outcome : Decision} {v : Address}

private theorem rejected (bad : v.toNat ≠ 0) : decodeFailedTarget v = 71 := by
  have nz : v ≠ 0#64 := by intro eq; rw [eq] at bad; contradiction
  simp [decodeFailedTarget,decodeFailedJump,nz]

private theorem root_mem (base kind v : Address) (s : Cpu) :
    (rootState base kind (decodeFailedState base v s)).mem = s.mem := by
  simp only [rootState,scalarRootState,rootBaseState,addRegister,tableBaseState,movePC,
    decodeFailedState,testRax]

private theorem root_base_work (base word : Address) (s : Cpu) :
    (rootBaseState base word s).regs.r15 = s.regs.r15 := rfl

private theorem root_table_work (base : Address) (s : Cpu) :
    (tableBaseState base s).regs.r15 = s.regs.r15 := rfl

private theorem root_work (base kind v : Address) (s : Cpu) :
    (rootState base kind (decodeFailedState base v s)).regs.r15 = s.regs.r15 := by
  simp only [rootState,scalarRootState,root_base_work,root_table_work]
  rfl

/-- A malformed encoding returns immediately. A scalar reads only the two
    root words. Only a list reaches the first-field lookup. -/
theorem decide_root (entry : SaveEntry initial)
    (here : Cursor initial 27 s)
    (work : s.regs.r15 = l.scratch.base)
    (arg : s.regs.rax = v)
    (decoded : Envelope l (byteView s.mem) body tag v.toNat outcome)
    (valid : canonical (sitePC initial.rip 71) = true) :
    ∃ t xs, Replay initial.rip (continuation initial) s xs t ∧ xs.length ≤ 10 ∧
      t.mem = s.mem ∧
      (t = (decodeFailedState initial.rip v s) ∨ t = rootState initial.rip 1#64 (decodeFailedState initial.rip v s) ∨
        t = rootState initial.rip 2#64 (decodeFailedState initial.rip v s)) ∧
      ((Cursor initial 71 t ∧
        ((outcome = .malformed ∧ xs = decodeFailedTrace initial.rip) ∨
         (outcome = .nonList ∧ xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l))) ∨
       (Cursor initial 33 t ∧ t.regs.r15 = l.scratch.base ∧
          xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (byteView t.mem) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (byteView t.mem) body tag fields outcome)) := by
  obtain ⟨test,after⟩ := decodeFailed_run entry here arg valid
  cases decoded with
  | malformed bad =>
    rw [rejected bad] at after
    exact ⟨_,_,test,by change 2 ≤ 10; decide,rfl,.inl rfl,.inl ⟨after,.inl ⟨rfl,rfl⟩⟩⟩
  | scalar rs success parsed data kind =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 29 := by rw [eq]; rfl
    rw [good] at after
    obtain ⟨check,endPC⟩ := root_run (l := l) (kind := 1#64) entry after work data.root_words.1 kind valid
    have target : scalarRootTarget 1#64 = 71 := by rfl
    rw [target] at endPC
    exact ⟨_,_,test.append check,by change 6 ≤ 10; decide,root_mem _ _ _ _,.inr (.inl rfl),.inl ⟨endPC,.inr ⟨rfl,rfl⟩⟩⟩
  | list rs fields outcome success parsed data kind root path =>
    have eq : v = 0#64 := BitVec.eq_of_toNat_eq success
    have good : decodeFailedTarget v = 29 := by rw [eq]; rfl
    rw [good] at after
    obtain ⟨check,endPC⟩ := root_run (l := l) (kind := 2#64) entry after work data.root_words.1 kind valid
    have target : scalarRootTarget 2#64 = 33 := by rfl
    rw [target] at endPC
    refine ⟨_,_,test.append check,by change 6 ≤ 10; decide,root_mem _ _ _ _,
      .inr (.inr rfl),.inr ⟨endPC,(root_work _ _ _ _).trans work,rfl,rs,fields,parsed,?_,root,?_⟩⟩
    · rw [root_mem]; exact data
    · rw [root_mem]; exact path

end Discv5.HandleMessage.X86_64
