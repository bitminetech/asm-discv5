import ImportedProofs.Secp256k1Sign.StepScheduleARM64
import ImportedProofs.Secp256k1Sign.StepFinishARM64
import ImportedProofs.Secp256k1Sign.StepSuccessARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L : Word → Prop} {v y z : State}

structure CommitGrant (P L K : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) (i : Input) (es : List Event) : Prop where
  prepare : PrepareGrant P L K l base s t i es
  handlers : ∀ v, PreparedRun L K l base t v i es →
    StreamAccess K l base (v.readReg64 .x19) (v.readReg64 (.gpr 22)) (v.readReg64 (.gpr 23)) i.node i.events v i.count es
  due : ∀ v y, PreparedRun L K l base t v i es → AtTimers K l base v y i es →
    Due K l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i es y

structure Committed (L K : Word → Prop) (l : LinkLayout) (base : Word)
    (t v y z : State) (i : Input) (es : List Event) : Prop where
  start : PreparedRun L K l base t v i es
  events : AtTimers K l base v y i es
  tail : Finished K l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i es y z
  result : Succeeded l base z
  code : (image l base).CodeLoaded (success z).mem

theorem Survey.commit (h : Survey P l base s t i)
    (g : SurveyAccess P l base s i)
    (ok : i.check = .ready es) (a : CommitGrant P L K l base s t i es) :
    ∃ v y z, Committed L K l base t v y z i es := by
  obtain ⟨v,r⟩ := h.prepare g ok a.prepare
  have ready := r
  obtain ⟨_,_,q⟩ := ready
  obtain ⟨y,d⟩ := q.first.process q.code q.live (a.handlers v r)
  obtain ⟨z,f⟩ := d.finish (a.due v y r d)
  obtain ⟨result,code⟩ := success_run f.pc f.code f.live
  exact ⟨v,y,z,r,d,f,result,code⟩

theorem Committed.returning (c : Committed L K l base t v y z i es)
    (h : Survey P l base s t i) (sub : ∀ q, K q → P q) :
    BeforeExit K l base s (success z) 0 := by
  obtain ⟨pc,zero,stack,mem,live⟩ := success_effect c.tail.pc
  obtain ⟨_,_,q⟩ := c.start
  refine ⟨pc,?_,zero,live.trans c.tail.live,c.code,?_⟩
  · exact stack.trans (c.tail.stack.trans (c.events.stack.trans (q.stack.trans h.stack)))
  · have kept : Stable K (opened s) t := fun p hp => h.saved p (sub p hp)
    have stable := ((kept.trans q.stable).trans c.events.kept).trans c.tail.stable
    intro p hp
    rw [mem]
    exact stable p hp

end Discv5.Step.ARM64
