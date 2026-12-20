import ImportedProofs.Secp256k1Sign.RecordRouteRISCV64
import ImportedProofs.Secp256k1Sign.RecordIssueRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath
  applyPeer_effects applyHistory applyHistory_system applyHistory_frame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u v : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

variable {sk : Vector UInt8 32} {r : CPU} {z : RegisterMachine}

open Discv5.IDSign.RISCV64 (hashImage Nested)

abbrev bodyStartTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) :=
  headTick l .content tick + xs.length
abbrev appendTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) :=
  bodyTick l .content (bodyStartTick l tick xs)

structure Enclosed (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Addr) (x : Input) (sk : Vector UInt8 32) (initial : CPU) (entered : RegisterMachine)
    (plan : Policy layout p) (tick : Nat) (s : CPU) (m n u : RegisterMachine) (t : CPU)
    (xs : List RLPHeader.RISCV64.Access) (v w : RegisterMachine) (r : CPU)
    (ys : List Copy.RISCV64.Access) : Prop where
  measure : Measured l state work x sk initial s
  small : (payload x).length ≤ 233
  setup : Dispatch layout p l Envelope.content.edge plan tick s (listBlock l .content) m n
  header : ListRun layout p l state work .content x s n plan (headTick l .content tick) u t xs
  copy : Dispatch layout p l Envelope.content.bodyEdge plan (bodyStartTick l tick xs) t
    (bodyBlock l .content) (resumeAt plan (headTick l .content tick) xs u) v
  body : AppendRun layout p l state work .content x [] t v plan (appendTick l tick xs) w r ys
  after : Ready layout p l initial entered r (resumeAt plan (appendTick l tick xs) ys w)
  kept : StateKept initial.mem r.mem state
  stateReg : t.reg 9 = state
  count : t.reg 18 = BitVec.ofNat 64 (payload x).length

theorem Measured.enclose (h : Measured l state work x sk initial s)
    (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (fit : (payload x).length ≤ 233) (space : Space state work)
    (code : ∀ q, (RLPHeader.RISCV64.textRegion (headPC l .content)).Contains q → layout.observed q)
    (header : ∀ n, Ready layout p l initial entered (listCall l .content s) n →
      HeaderWindow layout (storeLayout p) (headPC l .content) state work n)
    (loan : ∀ (t : CPU) v, t.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart .content) →
      t.reg 2 + 112 = work → Ready layout p l initial entered (bodyCall l .content t) v →
      CopyLoan layout p (bodyPC l .content) (scratchInput work) (scratchOutput work) v)
    (plan : Policy layout p) (tick : Nat) :
    ∃ n u t xs v w r ys, Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys := by
  obtain ⟨n,u,t,xs,setup,first,after⟩ :=
    a.header os seen fit (h.proceed fit) h.stack h.size h.prior code header plan tick
  have pc : t.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart .content) := by
    rw [first.pc,first.start,BitVec.add_assoc];rfl
  obtain ⟨v,copy,ready⟩ := after.body os pc plan (bodyStartTick l tick xs)
  obtain ⟨w,r,ys,next⟩ := first.append_content space h.size ready.view (loan t v pc (by rw [first.stack];exact first.top) ready) plan (appendTick l tick xs)
  exact ⟨n,u,t,xs,v,w,r,ys,h,fit,setup,first,copy,next,next.ready ready os fit,
    h.kept.trans (first.written.kept.trans next.result.kept),first.stateReg.trans h.ptr,first.count.trans h.size⟩

variable {n w : RegisterMachine} {xs : List RLPHeader.RISCV64.Access} {ys : List Copy.RISCV64.Access}

abbrev digestTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) (ys : List Copy.RISCV64.Access) :=
  appendTick l tick xs + ys.length

abbrev hashTick (l : LinkLayout) (tick : Nat) (xs : List RLPHeader.RISCV64.Access) (ys : List Copy.RISCV64.Access) :=
  digestTick l tick xs ys + (slice l 45 5).length + 1

theorem Enclosed.digest (h : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys)
    (os : LoopPlatform layout p l state work initial entered)
    (room : HashSpace state work (scratch (digestCall l r)))
    (grant : ∀ z, Ready layout p l initial entered (digestCall l r) z → HashEntry layout p (hashImage l) (digestCall l r) z) :
    ∃ z final out events, Dispatch layout p l .digest plan (digestTick l tick xs ys) r (slice l 45 5)
      (resumeAt plan (appendTick l tick xs) ys w) z ∧ Ready layout p l initial entered (digestCall l r) z ∧
      HashRun layout p l state work x r z plan (hashTick l tick xs ys) final out events := by
  obtain ⟨steps,site,_⟩ := h.body.digest h.after.caller h.small
  obtain ⟨z,ran,next⟩ := h.after.dispatch os steps rfl site plan (digestTick l tick xs ys)
  obtain ⟨final,out,events,done⟩ := hash_run h.body h.after.caller h.small h.stateReg h.count room
    (grant z next) plan (hashTick l tick xs ys)
  exact ⟨z,final,out,events,ran,next,done⟩

theorem Enclosed.issue {final out events} {c : Nested (linkedAddress l + relative l .sign)}
    (h : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys)
    (data : StateInput initial.mem state x sk)
    (digest : HashRun layout p l state work x r z plan (hashTick l tick xs ys) final out events)
    (code : CallerCode l out) (call : c.cpu = signCall l out) : Issued l state work x sk initial.mem out c :=
  digest.issue code data h.kept call

end Discv5.RecordBuild.RISCV64
