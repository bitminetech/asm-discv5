import ImportedProofs.Secp256k1Sign.RecordStoreEventsRISCV64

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

variable {signer : CPU}

open Discv5.Reseed.RISCV64 (NativeEffects)

abbrev PartTrace := List Crypto.RISCV64.Access
abbrev StoreTrace := PartTrace × PartTrace
abbrev SiteTrace := PartTrace × PartTrace × PartTrace × PartTrace

inductive StoreSeen (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sig : ByteArray) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) : CPU → RegisterMachine → List Copy.RISCV64.Access → Option StoreTrace → Prop where
  | reject {a} (big : 300 < (wire x sig).length)
      (guard : Segment layout p l plan tick s (slice l 69 5) start a) :
      StoreSeen layout p l state work x sig plan tick s start (execute recordGuard s) a [] none
  | release {a b c d f u out events} (small : (wire x sig).length ≤ 300)
      (guard : Segment layout p l plan tick s (slice l 69 5) start a)
      (setup : Dispatch layout p l .publish plan (storeTick l tick) (execute recordGuard s) (slice l 74 3) a b)
      (entry : u = publishing l (execute recordGuard s))
      (view : VirtualState layout b u) (args : PublishArgs l s u state work (wire x sig))
      (copy : Transfer layout p (linkedAddress l + relative l .publish) b c
        u.mem (wire x sig) events plan (copyTick l tick))
      (after : VirtualState layout (resumeAt plan (copyTick l tick) events c) out)
      (effects : NativeEffects b (resumeAt plan (copyTick l tick) events c))
      (zero : Segment layout p l plan (copyTick l tick + events.length) out (slice l 78 1)
        (resumeAt plan (copyTick l tick) events c) f)
      (atZero : out.pc = linkedAddress l + 0xf8)
      (frame : out.reg 2 = s.reg 2)
      (memory : out.mem = published s.mem state (wire x sig))
      (eq : d = execute successOps out) :
      StoreSeen layout p l state work x sig plan tick s start d f events
        (some (storeSites l (execute recordGuard s) out))

inductive ProductionSeen (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray)
    (initial : CPU) (entered : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) (v : CPU) (f : RegisterMachine)
    (xs : List RLPHeader.RISCV64.Access) (ys : List RLPBytes.RISCV64.Access)
    (events : List Copy.RISCV64.Access) : SiteTrace → Prop where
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
      (pc : v.pc = linkedAddress l + 0xd8) (stack : v.reg 2 + 112 = work) (ptr : v.reg 9 = state) :
      ProductionSeen layout p l state work x sk m sig initial entered plan tick s start v f xs ys events
        (tailSites l s t u v)

inductive Closing (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sk : Vector UInt8 32) (m : Arm64.Memory)
    (initial : CPU) (entered : RegisterMachine) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) :
    CPU → RegisterMachine → Option TailEvents → Option (SiteTrace × Option StoreTrace) → Prop where
  | failed (error : s.reg 10 ≠ 0) :
      Closing layout p l state work x sk m initial entered plan tick s start s start none none
  | built {v f out last sig xs ys body trace storage sites}
      (ok : s.reg 10 = 0)
      (run : ProductionSeen layout p l state work x sk m sig initial entered plan tick s start v f xs ys body sites)
      (pub : StoreSeen layout p l state work x sig plan (payloadTick l tick xs ys + body.length)
        v (resumeAt plan (payloadTick l tick xs ys) body f) out last trace storage) :
      Closing layout p l state work x sk m initial entered plan tick s start out last
        (some ⟨xs,ys,body,(wire x sig).length,trace⟩)
        (some (sites,storage))

theorem RecordTail.closing {sk' m' s' out out' first second initial' entered' start' last last'}
    (one : RecordTail layout p l state work x sk m initial entered plan tick s start out last first)
    (two : RecordTail layout p l state work x sk' m' initial' entered' env now s' start' out' last' second)
    (status : s.reg 10 = s'.reg 10) (release : reference x sk = reference x sk') :
    ∃ obs, Closing layout p l state work x sk m initial entered plan tick s start out last first obs ∧
      Closing layout p l state work x sk' m' initial' entered' env now s' start' out' last' second obs := by
  cases one with
  | failed error =>
    cases two with
    | failed other => exact ⟨none,.failed error,.failed other⟩
    | built ok => exact (error (status.trans ok)).elim
  | built ok left pub =>
    cases two with
    | failed error => exact (error (status.symm.trans ok)).elim
    | built ok' right pub' =>
      have size := (left.public right release).2.2.2.1
      cases left with
      | run go hd toSig encoded toCopy cp after cand cur pc sp ptr =>
       cases right with
       | run go' hd' toSig' encoded' toCopy' cp' after' cand' cur' pc' sp' ptr' =>
        have sites := tail_sites_public (l := l) (hd.start.trans hd'.start.symm)
          (hd.pc.trans (by rw [hd'.pc,hd.start,hd'.start])) (cp.start.trans cp'.start.symm) (pc.trans pc'.symm)
        have left := ProductionSeen.run go hd toSig encoded toCopy cp after cand cur pc sp ptr
        have right := ProductionSeen.run go' hd' toSig' encoded' toCopy' cp' after' cand' cur' pc' sp' ptr'
        cases pub with
        | reject big guard =>
          cases pub' with
          | release fit => omega
          | reject big' guard' =>
            refine ⟨_,.built ok left (.reject big guard),?_⟩
            rw [sites]
            exact .built ok' right (.reject big' guard')
        | release fit guard setup entry view args copy afterCopy effects zero atZero frame memory eq =>
          cases pub' with
          | reject big => omega
          | release fit' guard' setup' entry' view' args' copy' afterCopy' effects' zero' atZero' frame' memory' eq' =>
            obtain ⟨ip,st⟩ := store_point cand after.caller pc cur sp ptr fit
            obtain ⟨ip',st'⟩ := store_point cand' after'.caller pc' cur' sp' ptr' fit'
            have store := store_sites_public (l := l) (ip.trans ip'.symm)
              (st.trans st'.symm) (atZero.trans atZero'.symm)
            refine ⟨_,.built ok left (.release fit guard setup entry view args copy afterCopy effects zero atZero frame memory eq),?_⟩
            rw [sites,store]
            exact .built ok' right (.release fit' guard' setup' entry' view' args' copy' afterCopy' effects' zero' atZero' frame' memory' eq')

end Discv5.RecordBuild.RISCV64
