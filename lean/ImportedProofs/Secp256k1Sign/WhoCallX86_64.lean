import ImportedProofs.Secp256k1Sign.WhoCodeX86_64
import X86.Effects

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 52000
set_option maxHeartbeats 32000000

def disp (l : LinkLayout) (e : Edge) : Val :=
  BitVec.ofInt 64 (targetOffset l e - site e - 5)

def callInstruction (l : LinkLayout) (e : Edge) : Instr := ⟨.call (.rel (disp l e)),5⟩

theorem assembled (l : LinkLayout) : (chunks l).flatMap Array.toList = bytes l := by
  cases l <;> decide +kernel

theorem call_decoded (l : LinkLayout) (e : Edge) :
    decodeAt l (site e) = some (callInstruction l e) ∧ site e + 5 ≤ byteLength (chunks l) := by
  have h : e ∈ edges := by cases e <;> simp [edges]
  have all : edges.all (fun a => decide
      (decodeAt l (site a) = some (callInstruction l a) ∧ site a + 5 ≤ byteLength (chunks l))) = true := by
    cases l <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all e h)

def enter (l : LinkLayout) (e : Edge) (base : Val) (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site e + 5))
  rip := base + BitVec.ofInt 64 (targetOffset l e)
}

theorem call_effect (l : LinkLayout) (e : Edge) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (site e))
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset l e)) = true) :
    step (callInstruction l e) s = enter l e base s := by
  have target : s.rip + 5#64 + disp l e = base + BitVec.ofInt 64 (targetOffset l e) := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases e <;> cases l <;> rfl
  rw [callInstruction, step_call_rel (disp l e) live (target.symm ▸ canonicalEntry), target, pc, enter,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end Discv5.OnWhoareyou.X86_64
