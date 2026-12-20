import ImportedProofs.Secp256k1Sign.RecordSealedRISCV64
import ImportedProofs.Secp256k1Sign.RecordRouteRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

theorem Sealed.ready (h : Sealed layout p l state work x sk m sig t c plan tick d u ys)
    (a : Ready layout p l initial entered (signatureCall l t) c)
    (os : LoopPlatform layout p l state work initial entered) :
    Ready layout p l initial entered u (resumeAt plan tick ys d) := by
  have high := (Envelope.record.bounds h.fits).2.2.1
  have size := h.called.pos.ready.size
  exact a.write os h.called.view (h.called.sys.trans (applyHistory_system _ _))
    (h.called.frame.trans (applyHistory_frame _ _))
    (off := sigOff x) (bs := field sig.data.toList) (by unfold sigOff;omega)
    (by rw [← sig_start];exact h.called.memory)

abbrev sigSetup (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) :=
  headTick l .record tick + xs.length

abbrev sigTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) :=
  sigSetup l tick xs + (slice l 63 2).length + 1

abbrev payloadTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access)
    (ys : List RLPBytes.RISCV64.Access) :=
  bodyTick l .record (sigTick l tick xs + ys.length)

inductive Produced (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray)
    (initial : CPU) (entered : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) (v : CPU) (f : RegisterMachine)
    (xs : List RLPHeader.RISCV64.Access) (ys : List RLPBytes.RISCV64.Access)
    (events : List Copy.RISCV64.Access) : Prop where
  | run {a b c d n t u}
      (setup : Dispatch layout p l Envelope.record.edge plan tick s (listBlock l .record) start a)
      (header : ListRun layout p l state work .record x s a plan (headTick l .record tick) b t xs)
      (toSig : Dispatch layout p l .signature plan (sigSetup l tick xs) t (slice l 63 2)
        (resumeAt plan (headTick l .record tick) xs b) c)
      (encoded : Sealed layout p l state work x sk m sig t c plan (sigTick l tick xs) d u ys)
      (toBody : Dispatch layout p l Envelope.record.bodyEdge plan (sigTick l tick xs + ys.length) u
        (bodyBlock l .record) (resumeAt plan (sigTick l tick xs) ys d) n)
      (copy : AppendRun layout p l state work .record x (unpack sig) u n plan (payloadTick l tick xs ys) f v events)
      (after : Ready layout p l initial entered v (resumeAt plan (payloadTick l tick xs ys) events f))
      (candidate : Candidate m v.mem state work x sk sig)
      (cursor : v.reg 10 = work + 1808 + BitVec.ofNat 64 (wire x sig).length)
      (pc : v.pc = linkedAddress l + 0xd8) (stack : v.reg 2 + 112 = work) (ptr : v.reg 9 = state)

theorem produce (signed : SignResult state work x sk m s.mem 0)
    (ready : Ready layout p l initial entered s start)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart .record)) (top : s.reg 2 + 112 = work)
    (st : s.reg 9 = state) (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (space : Space state work)
    (code : ∀ q, (RLPHeader.RISCV64.textRegion (headPC l .record)).Contains q → layout.observed q)
    (visible : ∀ q, (textRegion (signaturePC l)).Contains q → layout.observed q)
    (header : ∀ n, Ready layout p l initial entered (listCall l .record s) n →
      HeaderWindow layout (storeLayout p) (headPC l .record) state work n)
    (raw : ∀ t c, CallerCode l t → t.pc = linkedAddress l + 0xc4 → t.reg 2 + 112 = work →
      Ready layout p l initial entered (signatureCall l t) c →
      ∀ sig, SignaturePosition (work) x sig c (signatureCall l t).mem →
      SignatureWindow layout p (signaturePC l) state work c)
    (loan : ∀ (u : CPU) n, u.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart .record) →
      u.reg 2 + 112 = work → Ready layout p l initial entered (bodyCall l .record u) n →
      CopyLoan layout p (bodyPC l .record) (scratchInput work) (scratchOutput work) n)
    (plan : Policy layout p) (tick : Nat) :
    ∃ sig v f xs ys events, Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events := by
  obtain ⟨a,b,t,xs,setup,first,after⟩ :=
    ready.header os seen signed.fits pc top len signed.prior code header plan tick
  have ip : t.pc = linkedAddress l + 0xc4 := by rw [first.pc,first.start,BitVec.add_assoc];rfl
  obtain ⟨steps,site,same,_⟩ := signature_args after.caller ip
  obtain ⟨c,toSig,atSig⟩ := after.dispatch os steps same site plan (sigSetup l tick xs)
  obtain ⟨sig,d,u,ys,second⟩ := first.seal signed st len after.caller atSig.view
    (raw t c after.caller ip (by rw [first.stack];exact first.top) atSig) visible plan (sigTick l tick xs)
  obtain ⟨n,toBody,atBody⟩ := (second.ready atSig os).body os second.pc plan (sigTick l tick xs + ys.length)
  obtain ⟨f,v,events,copy,candidate,cursor,atGuard,sp,ptr⟩ :=
    second.assemble space atBody.view (loan u n second.pc second.stack atBody) plan (payloadTick l tick xs ys)
  exact ⟨sig,v,f,xs,ys,events,.run setup first toSig second toBody copy (copy.ready atBody os signed.fits)
    candidate cursor atGuard sp ptr⟩

theorem Produced.public {sk' m' sig' initial' entered' s' start' v' f' xs' ys' events'}
    (one : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events)
    (two : Produced layout p l state work x sk' m' sig' initial' entered' env now s' start' v' f' xs' ys' events')
    (release : reference x sk = reference x sk') :
    xs = xs' ∧ ys.map byteAccess = ys'.map byteAccess ∧ events = events' ∧
      (wire x sig).length = (wire x sig').length ∧
      ((wire x sig).length ≤ 300 → wire x sig = wire x sig') := by
  cases one with
  | run _ head _ encoded _ copy _ candidate _ _ _ _ =>
    cases two with
    | run _ head' _ encoded' _ copy' _ candidate' _ _ _ _ =>
      exact ⟨head.public head',encoded.called.public encoded'.called,copy.public copy',
        candidate.disclosure candidate' release⟩

end Discv5.RecordBuild.RISCV64
