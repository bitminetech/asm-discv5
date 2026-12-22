import ImportedProofs.Secp256k1Sign.StepSelectRoute
import ImportedProofs.Secp256k1Sign.StepIssueX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def choicePC : Option Choice → Nat
  | some .packet => 636
  | some .peer => 649
  | some .query => 662
  | some .change => 679
  | none => 610

def routePC : Route → Nat
  | .packet => 642
  | .peer => 655
  | .query => 668
  | .record => 685
  | .skip => 610

def choiceDelta : Choice → Word
  | .packet => 7
  | .peer => 7
  | .query => 11
  | .change => (-75)

def choiceCode : Choice → List Instr
  | .packet => chooseCode 1 7
  | .peer => chooseCode 2 7
  | .query => chooseCode 3 11
  | .change => changeCode

open Discv5.PacketEncode.X86_64 (is_different is_higher)

def choiceTest (c : Choice) : Cc := if c = .change then .a else .ne

def ChoiceTargets (base : Word) :=
  ∀ c : Choice, canonical (base + BitVec.ofNat 64 (choicePC c.next)) = true

theorem choice_effect (s : Cpu) (base : Word) (c : Choice)
    (pc : s.rip = base + BitVec.ofNat 64 (choicePC (some c)))
    (live : s.ms = none) (safe : ChoiceTargets base) :
    let u := execute (choiceCode c) s
    u.rip = base + BitVec.ofNat 64
      (if c.bypass s.regs.rax then choicePC c.next else routePC c.result) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let f := Flags.sub .q s.regs.rax c.value s.flags
  let u := {s with rip := s.rip + 4, flags := f}
  have eq : choiceCode c =
      [⟨.bin .cmp .q (.reg .rax) (.imm c.value),4⟩,⟨.jcc (choiceTest c) (choiceDelta c),2⟩] := by
    cases c <;> rfl
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.imm c.value),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,f,Cpu.getReg,Regs.get]
  have jump : u.rip + BitVec.ofNat 64 2 + choiceDelta c =
      base + BitVec.ofNat 64 (choicePC c.next) := by
    change s.rip+4+2+choiceDelta c = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    cases c <;> rfl
  have cond : (choiceTest c).eval u.flags = c.bypass s.regs.rax := by
    cases c <;> first | exact is_different _ _ _ | exact is_higher _ _ _
  simp only [eq,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [step_jcc _ _ (show u.ms = none from live) (fun _ => jump.symm ▸ safe c),cond]
  split
  · exact ⟨jump,rfl,live,rfl,rfl⟩
  · refine ⟨?_,rfl,live,rfl,rfl⟩
    change s.rip + 4 + 2 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases c <;> rfl

end Discv5.Step.X86_64
