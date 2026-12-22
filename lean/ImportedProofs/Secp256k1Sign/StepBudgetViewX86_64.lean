import ImportedProofs.Secp256k1Sign.StepOpeningRowsX86_64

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

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {K L : Word → Prop} {j : Input} {ops : List Instr} {xs : List Checkpoint}

def budgetView (s : Cpu) (ops : List Instr) :=
  budgetRows (s.regs.rsp - 72) s.regs.r8 ops.length

theorem BudgetLog.data (h : BudgetLog l A base s t i xs ops)
    (a : Permit P L K l A base s i) :
    if i.scratch < 65536 then budgetView s ops = []
    else ∃ v, Validation l A.executable base i.events (scanning s) 0 i.count v xs ∧
      Run l A.executable base v ops t ∧
      cursorData ops v = budgetView s ops := by
  unfold BudgetLog at h
  split at h
  next small =>
    rw [if_pos small,h]; rfl
  next room =>
    obtain ⟨first,_,v,walk,last,rfl,_⟩ := h
    have enough := Nat.le_of_not_lt room
    rw [if_neg room]
    refine ⟨v,walk,last,?_⟩
    have g := a.survey.scan enough
    have size := a.survey.size
    unfold scratchBytes at size
    obtain ⟨_,_,_,code⟩ := a.entry.ready (by rwa [size]) g.data g.stream
    have f := (g.grant.fetch first g.text walk.traverse .start code).2
    rw [budget_data _ f.live a.entry.bad,budgetView,f.actions,a.output_at_scan enough,
      f.stack,(a.entry.scan_frame a.survey enough).1]

theorem PublicCall.budgetView {ops' : List Instr} (pub : PublicCall s t i j)
    (eq : ops = ops') :
    Discv5.Step.X86_64.budgetView s ops = Discv5.Step.X86_64.budgetView t ops' := by
  unfold Discv5.Step.X86_64.budgetView
  rw [pub.output,pub.stack,eq]

end Discv5.Step.X86_64
