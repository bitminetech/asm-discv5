import ImportedProofs.Discv5NodesRecord.ARM64Decision

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.OnAddNode.ARM64 (load64)
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (DecoderLayout ParserCalls AuthenticationCalls ParserCallImages
  AuthenticationImages Invocation ParserDataMap)
open Discv5.Bucket.ARM64 (stack)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Only the linked code, constants, and placement are fixed by the loader.
    Replacing all stack and workspace bytes is permitted. -/
structure DecoderImages (d : DecoderLayout) (t : State) : Prop where
  code : (ENRDecode.ARM64.Image.program d.base d.target).CodeLoaded (d.view t).mem
  parser : ParserCallImages d.base d.target d.scratch d.out d.stack (d.view t).mem
  auth : AuthenticationImages d.base d.target d.sha d.keccak d.calls d.scratch d.out d.stack (d.view t)

structure DecodeLoad (l : Layout) (s : State) (d : DecoderLayout) where
  images : ∀ t : State, (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a →
    t.mem.cells a = s.mem.cells a) → DecoderImages d t
  separate : ∀ i < (ENRDecode.ARM64.Image.program d.base d.target).code.length,
    ¬l.stack.Contains (d.base + BitVec.ofNat 64 i) ∧ ¬l.workspace.Contains (d.base + BitVec.ofNat 64 i)
  buffers : ∀ a, d.scratch.Contains a ∨ d.out.Contains a ∨ d.stack.Contains a → ¬d.immutable a
  permissions : d.plan.Grants s.mem
  outside : ¬d.scope.protected (sitePC s.pc 49)
  parser : ParserCalls d.base d.target
  auth : AuthenticationCalls d.base d.target

variable {l : Layout} {desc : Descriptor l} {s u : State} {images : Binding}

theorem DecodeSite.outside (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (w : ¬l.workspace.Contains a) (k : ¬l.stack.Contains a) :
    u.mem.cells a = s.mem.cells a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (site.frame a (fun r => w ((Layout.record_inside v).2 a r))
    (fun d => w ((Layout.decoder_inside v).2 a d))).trans (spilled_cells h.save save)

theorem DecodeSite.grants (site : DecodeSite desc s u) {d : DecoderLayout}
    (g : d.plan.Grants s.mem) : d.plan.Grants u.mem := by
  constructor
  · intro a hit
    have data := g.data a hit
    exact ⟨(congrArg (fun p : Option Perm => p.r) (site.perm a)).trans data.1,site.eager a data.2⟩
  · intro a hit
    rw [site.perm]
    exact g.writable a hit
  · intro a hit code
    rw [site.perm]
    exact g.code a hit code

theorem decoder_invocation (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l s (deployment l s images)) :
    ∃ c : Invocation (deployment l s images), c.cpu = u ∧ c.wire = desc.wire ∧ c.off = 24 := by
  let d := deployment l s images
  have loaded := loan.images u (site.outside v h)
  have entry := decoder_buffers (images := images) site v h.target small loaded.code
    (fun a x fetch => loan.buffers a (.inr (x.symm)) (.inl fetch)) loan.separate
  have mapping (enough : 10240 ≤ d.scratch.bytes) : ParserDataMap d.scratch d.out (d.view u).mem :=
    ⟨fun a hit => (d.plan.read u.mem a).mpr (.inr (.inr ⟨enough,.inl hit⟩)),
     fun a hit => exclusive_write d.plan u.mem a (.inr ⟨enough,.inl hit⟩)
       (fun fetch => loan.buffers a (.inl hit) (.inl fetch)),
     fun a hit => (d.plan.read u.mem a).mpr (.inr (.inr ⟨enough,.inr hit⟩))⟩
  have ret := h.save.callerImage 49
  refine ⟨⟨u,24,desc.wire,⟨entry,mapping,loaded.parser,loaded.auth,?_⟩,site.grants loan.permissions,
    loan.parser,loan.auth,?_,?_,loan.buffers⟩,rfl,rfl,rfl⟩
  · rw [site.ret]; exact loan.outside
  · rw [site.ret]; exact ret.1
  · rw [site.ret,Memory.canExec,same_grant site.perm]; exact ret.2.1

end Discv5.NodesRecord.ARM64
