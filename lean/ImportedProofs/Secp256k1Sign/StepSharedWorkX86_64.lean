import ImportedProofs.Secp256k1Sign.StepTailPairX86_64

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

variable {K L Q M R : Word → Prop} {j : Input} {a d w v y z : Cpu}

/-- Handler obligations apply only at reached prefixes of the accepted stream.
    The timer and wakeup policies apply after that same stream. -/
structure SharedWork (K R : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (a d : Cpu) (i j : Input) (es : List Event) : Prop where
  stream : QueuePublic K R l A base a d i es
  finish : ∀ y z, AtTimers K l A base a y i es → AtTimers R l A base d z j es →
    QueuePair l A base a d i es y z →
    TailPublic K R l A base a.regs.rbx a.regs.r14 d.regs.rbx d.regs.r14 i j es y z

structure Shared (P L K Q M R : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s w : Cpu) (i j : Input) : Prop where
  request : Comparable P Q l A base s w i j
  ready : ∀ t v es a d, Survey P l A base s t i → Survey Q l A base w v j →
    i.check = .ready es → PreparedRun L K l A base t a i es →
    PreparedRun M R l A base v d j es → SharedWork K R l A base a d i j es

def Together (L K M R : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (t v : Cpu)
    (i j : Input) (es : List Event) (f g : Cpu) :=
  ∃ a d y z, Committed L K l A base t a y f i es ∧ Committed M R l A base v d z g j es ∧
    QueuePair l A base a d i es y z ∧ TailPair K R l A base a.regs.rbx a.regs.r14 d.regs.rbx d.regs.r14 i j es y z f g

theorem Shared.commits (pub : Shared P L K Q M R l A base s w i j)
    (one : Permit P L K l A base s i) (two : Permit Q M R l A base w j)
    (h : Survey P l A base s t i) (k : Survey Q l A base w v j)
    (ok : i.check = .ready es) :
    ∃ f g, Together L K M R l A base t v i j es f g := by
  have req := pub.request.call.request
  have ok' := req.check.symm.trans ok
  have left := one.commit t es h ok
  have right := two.commit v es k ok'
  obtain ⟨a,start⟩ := h.prepare one.entry one.survey ok left.prepare
  obtain ⟨d,start'⟩ := k.prepare two.entry two.survey ok' right.prepare
  have work := pub.ready t v es a d h k ok start start'
  obtain ⟨_,_,q⟩ := show PreparedRun L K l A base t a i es from start
  obtain ⟨_,_,q'⟩ := show PreparedRun M R l A base v d j es from start'
  obtain ⟨y,z,first,second,events⟩ := QueuePublic.pair work.stream req q.first q'.first
    q.code q.live q'.code q'.live (left.handlers a start) (right.handlers d start')
  have due := left.due a y start first
  have due' := right.due d z start' second
  have last := work.finish y z first second events
  obtain ⟨site⟩ := due.timers.site due.text first.pc first.code first.live
  obtain ⟨site'⟩ := due'.timers.site due'.text second.pc second.code second.live
  obtain ⟨u,u',m,m',timed,timed',eq⟩ := last.clocks.pair site site'
  obtain ⟨f,n,done,wake⟩ := timed.finish due
  obtain ⟨g,n',done',wake'⟩ := timed'.finish due'
  obtain ⟨result,code⟩ := success_run done.pc done.code done.live left.sep
  obtain ⟨result',code'⟩ := success_run done'.pc done'.code done'.live right.sep
  exact ⟨f,g,a,d,y,z,⟨start,first,done,result,code⟩,⟨start',second,done',result',code'⟩,
    events,u,u',m,m',n,n',timed,timed',wake,wake',eq,
    (last.deadlines timed timed' wake wake').trace⟩

end Discv5.Step.X86_64
