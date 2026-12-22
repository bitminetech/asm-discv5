import ImportedProofs.Secp256k1Sign.StepScheduleX86_64
import ImportedProofs.Secp256k1Sign.StepFinishX86_64
import ImportedProofs.Secp256k1Sign.StepSuccessX86_64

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

variable {K L : Word → Prop} {v y z : Cpu}

structure CommitGrant (P L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) (i : Input) (es : List Event) : Prop where
  prepare : PrepareGrant P L K l A base s t i es
  handlers : ∀ v, PreparedRun L K l A base t v i es →
    StreamAccess K l A base v.regs.rbx v.regs.r13 v.regs.r14 i.node i.events v i.count es
  due : ∀ v y, PreparedRun L K l A base t v i es → AtTimers K l A base v y i es →
    Due K l A base v.regs.rbx v.regs.r14 i es y
  sep : ∀ q, A.executable q → ¬A.writable q

structure Committed (L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (t v y z : Cpu) (i : Input) (es : List Event) : Prop where
  start : PreparedRun L K l A base t v i es
  events : AtTimers K l A base v y i es
  tail : Finished K l A base v.regs.rbx v.regs.r14 i es y z
  result : Succeeded l A base z
  code : Installed l A.executable base (success z)

theorem Survey.commit (h : Survey P l A base s t i)
    (b : Begin l A base s) (g : SurveyAccess P l A base s i)
    (ok : i.check = .ready es) (a : CommitGrant P L K l A base s t i es) :
    ∃ v y z, Committed L K l A base t v y z i es := by
  obtain ⟨v,r⟩ := h.prepare b g ok a.prepare
  have ready := r
  obtain ⟨_,_,q⟩ := ready
  obtain ⟨y,d⟩ := q.first.process q.code q.live (a.handlers v r)
  obtain ⟨z,f⟩ := d.finish (a.due v y r d)
  obtain ⟨result,code⟩ := success_run f.pc f.code f.live a.sep
  exact ⟨v,y,z,r,d,f,result,code⟩

theorem Committed.returning (c : Committed L K l A base t v y z i es)
    (h : Survey P l A base s t i) (sub : ∀ q, K q → P q) :
    BeforeExit K l A base s (success z) 0 := by
  obtain ⟨pc,zero,stack,mem,live⟩ := success_effect c.tail.pc c.tail.live
  obtain ⟨_,_,q⟩ := c.start
  refine ⟨pc,?_,zero,live.trans c.tail.live,c.code,?_⟩
  · exact stack.trans (c.tail.stack.trans (c.events.stack.trans (q.stack.trans h.stack)))
  · have kept : Stable K (opened s) t := fun p hp => h.saved p (sub p hp)
    have stable := ((kept.trans q.stable).trans c.events.kept).trans c.tail.stable
    intro p hp
    rw [mem]
    exact stable p hp

end Discv5.Step.X86_64
