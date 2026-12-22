import ImportedProofs.Secp256k1Sign.StepScheduleRISCV64
import ImportedProofs.Secp256k1Sign.StepFinishRISCV64
import ImportedProofs.Secp256k1Sign.StepSuccessRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L : Word → Prop} {v y z : CPU}

structure CommitGrant (P L K : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : CPU) (i : Input) (es : List Event) : Prop where
  prepare : PrepareGrant P L K l base s t i es
  handlers : ∀ v, PreparedRun L K l base t v i es →
    StreamAccess K l base (v.reg 9) (v.reg 20) (v.reg 21) i.node i.events v i.count es
  due : ∀ v y, PreparedRun L K l base t v i es → AtTimers K l base v y i es →
    Due K l base (v.reg 9) (v.reg 21) i es y

structure Committed (L K : Word → Prop) (l : LinkLayout) (base : Word)
    (t v y z : CPU) (i : Input) (es : List Event) : Prop where
  start : PreparedRun L K l base t v i es
  events : AtTimers K l base v y i es
  tail : Finished K l base (v.reg 9) (v.reg 21) i es y z
  result : Succeeded l base z
  code : Installed l base (success z)

theorem Survey.commit (h : Survey P l base s t i)
    (g : SurveyAccess P l base s i)
    (ok : i.check = .ready es) (a : CommitGrant P L K l base s t i es) :
    ∃ v y z, Committed L K l base t v y z i es := by
  obtain ⟨v,r⟩ := h.prepare g ok a.prepare
  have ready := r
  obtain ⟨_,_,q⟩ := ready
  obtain ⟨y,d⟩ := q.first.process q.code (a.handlers v r)
  obtain ⟨z,f⟩ := d.finish (a.due v y r d)
  obtain ⟨result,code⟩ := success_run f.pc f.code
  exact ⟨v,y,z,r,d,f,result,code⟩

theorem Committed.returning (c : Committed L K l base t v y z i es)
    (h : Survey P l base s t i) (sub : ∀ q, K q → P q)
    (gp : z.reg 3 = s.reg 3) (tp : z.reg 4 = s.reg 4) :
    BeforeExit K l base s (success z) 0 := by
  obtain ⟨pc,zero,stack,mem,rgp,rtp⟩ := success_effect c.tail.pc
  obtain ⟨_,_,q⟩ := c.start
  refine ⟨pc,?_,zero,rgp.trans gp,rtp.trans tp,c.code,?_⟩
  · exact stack.trans (c.tail.stack.trans (c.events.stack.trans (q.stack.trans h.stack)))
  · have kept : Stable K (opened s) t := fun p hp => h.saved p (sub p hp)
    have stable := ((kept.trans q.stable).trans c.events.kept).trans c.tail.stable
    intro p hp
    rw [mem]
    exact stable p hp

end Discv5.Step.RISCV64
