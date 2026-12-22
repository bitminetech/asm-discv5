import ImportedProofs.Secp256k1Sign.StepTailPairARM64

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

variable {K L Q M R : Word → Prop} {j : Input} {a d w v y z : State}

/-- Handler obligations apply only at reached prefixes of the accepted stream.
    The timer and wakeup policies apply after that same stream. -/
structure SharedWork (K R : Word → Prop) (l : LinkLayout) (base : Word)
    (a d : State) (i j : Input) (es : List Event) : Prop where
  stream : QueuePublic K R l base a d i es
  finish : ∀ y z, AtTimers K l base a y i es → AtTimers R l base d z j es →
    QueuePair l base a d i es y z →
    TailPublic K R l base (a.readReg64 .x19) (a.readReg64 (.gpr 23)) (d.readReg64 .x19) (d.readReg64 (.gpr 23)) i j es y z

structure Shared (P L K Q M R : Word → Prop) (l : LinkLayout) (base : Word)
    (s w : State) (i j : Input) : Prop where
  request : Comparable P Q l base s w i j
  ready : ∀ t v es a d, Survey P l base s t i → Survey Q l base w v j →
    i.check = .ready es → PreparedRun L K l base t a i es →
    PreparedRun M R l base v d j es → SharedWork K R l base a d i j es

def Together (L K M R : Word → Prop) (l : LinkLayout) (base : Word) (t v : State)
    (i j : Input) (es : List Event) (f g : State) :=
  ∃ a d y z, Committed L K l base t a y f i es ∧ Committed M R l base v d z g j es ∧
    QueuePair l base a d i es y z ∧ TailPair K R l base (a.readReg64 .x19) (a.readReg64 (.gpr 23)) (d.readReg64 .x19) (d.readReg64 (.gpr 23)) i j es y z f g

theorem Shared.commits (pub : Shared P L K Q M R l base s w i j)
    (one : Permit P L K l base s i) (two : Permit Q M R l base w j)
    (h : Survey P l base s t i) (k : Survey Q l base w v j)
    (ok : i.check = .ready es) :
    ∃ f g, Together L K M R l base t v i j es f g := by
  have req := pub.request.call.request
  have ok' := req.check.symm.trans ok
  have left := one.commit t es h ok
  have right := two.commit v es k ok'
  obtain ⟨a,start⟩ := h.prepare one.survey ok left.prepare
  obtain ⟨d,start'⟩ := k.prepare two.survey ok' right.prepare
  have work := pub.ready t v es a d h k ok start start'
  obtain ⟨_,_,q⟩ := show PreparedRun L K l base t a i es from start
  obtain ⟨_,_,q'⟩ := show PreparedRun M R l base v d j es from start'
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
  obtain ⟨result,code⟩ := success_run done.pc done.code done.live
  obtain ⟨result',code'⟩ := success_run done'.pc done'.code done'.live
  exact ⟨f,g,a,d,y,z,⟨start,first,done,result,code⟩,⟨start',second,done',result',code'⟩,
    events,u,u',m,m',n,n',timed,timed',wake,wake',eq,
    (last.deadlines timed timed' wake wake').trace⟩

end Discv5.Step.ARM64
