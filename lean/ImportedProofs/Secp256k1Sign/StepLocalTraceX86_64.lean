import ImportedProofs.Secp256k1Sign.StepTailRowsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L Q M R : Word → Prop} {j : Input}
  {x v w t' x' v' : Cpu} {tr tr' : Report}

structure Loans (scope : BorrowScope) (s : Cpu) (i : Input) : Prop where
  survey : SurveyLoan scope s i
  commit : ∀ es, i.check = .ready es → CommitLoan scope s i

structure LocalTrace where
  report : Report
  boundary : BoundaryRows
  setup : ReadRows
  loop : List ReadRows
  finish : ReadRows

def localTrace (s x : Cpu) (i : Input) (tr : Report) : LocalTrace :=
  ⟨tr,boundaryRows s x i tr,
    if tr.step.seed.isSome then setupRows s else [],
    tr.loop.map iterationRows,
    if tr.step.seed.isSome then tailRows (s.regs.rsp - 72) else []⟩

def LocalTrace.blocks (log : LocalTrace) : List ReadRows :=
  log.boundary.blocks ++ [log.setup,log.finish] ++ log.loop

def LocalTrace.safe (log : LocalTrace) (scope : BorrowScope) :=
  ∀ rows ∈ log.blocks, RowsLoan scope rows

theorem Observed.local_same (one : Observed P L K l A base s t x v i tr)
    (two : Observed Q M R l A base w t' x' v' j tr')
    (a : Permit P L K l A base s i) (d : Permit Q M R l A base w j)
    (pub : Comparable P Q l A base s w i j) :
    localTrace s x i tr = localTrace w x' j tr' := by
  have eq := one.same two a d pub
  subst tr'
  rw [localTrace,localTrace,one.boundary two a d pub,setupRows,setupRows,clockRows,clockRows,
    pub.call.state,pub.call.tick,pub.call.events,pub.call.scratch,pub.call.output,pub.call.stack]

theorem SeedLog.ready {ops seed} (h : SeedLog L K l A base t i x ops seed)
    (hit : seed.isSome) : ∃ es, i.check = .ready es := by
  cases h with
  | reject => contradiction
  | send ok => exact ⟨_,ok⟩

theorem Observed.local_safe (one : Observed P L K l A base s t x v i tr)
    (a : Permit P L K l A base s i) (loans : Loans scope s i) :
    (localTrace s x i tr).safe scope := by
  intro rows hit
  simp only [LocalTrace.blocks,localTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with ((boundary | rfl | rfl) | loop)
  · exact one.boundary_safe a loans.survey _ boundary
  · split
    next yes =>
      obtain ⟨_,ok⟩ := one.record.reseed.ready yes
      exact (loans.commit _ ok).setup ok
    next => simp [RowsLoan]
  · split
    next => exact loans.survey.tail
    next => simp [RowsLoan]
  · obtain ⟨it,mem,rfl⟩ := List.mem_map.mp loop
    exact (one.loop_safe a loans.survey it mem).1

end Discv5.Step.X86_64
