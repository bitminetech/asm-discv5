import ImportedProofs.Secp256k1Sign.StepRouteFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def argCode (r : Route) : List Instr := if r = .query then queryCode else []

def handlerPC (r : Route) := match r.callee with
  | some edge => site edge
  | none => 610

theorem arg_fragment (l : LinkLayout) {s : Cpu} {base : Word} (r : Route)
    (pc : s.rip = base + BitVec.ofNat 64 (routePC r)) :
    Fragment l base s (argCode r) := by
  by_cases q : r = .query
  · subst r
    exact .atOffset 668 _ ((dispatch_decoded l).slice 13 _ _ rfl) (by decide +kernel) pc
  · rw [argCode,if_neg q];exact .empty

theorem arg_effect (s : Cpu) (base : Word) (r : Route)
    (pc : s.rip = base + BitVec.ofNat 64 (routePC r)) (live : s.ms = none) :
    let t := execute (argCode r) s
    t.rip = base + BitVec.ofNat 64 (handlerPC r) ∧
    t.regs.rsi = r.argument s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    t.regs.rsp = s.regs.rsp ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  by_cases q : r = .query
  · subst r
    simp only [argCode,↓reduceIte,queryCode,execute,List.foldl_cons,List.foldl_nil]
    rw [Discv5.Bucket.X86_64.immediate_add _ _ _ _ live]
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,live,rfl⟩
    · change s.rip + 4 = base + 672
      rw [pc,BitVec.add_assoc]
      rfl
    · simp [Route.argument,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,Value.writeView_q]
  · rw [argCode,if_neg q]
    have dest : routePC r = handlerPC r := by cases r <;> first | rfl | contradiction
    rw [dest] at pc
    exact ⟨pc,(if_neg q).symm,rfl,rfl,rfl,rfl,rfl,live,rfl⟩

end Discv5.Step.X86_64
