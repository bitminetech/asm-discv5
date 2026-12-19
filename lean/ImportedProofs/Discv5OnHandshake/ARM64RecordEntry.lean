import ImportedProofs.Discv5OnHandshake.ARM64RecordBuffers

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (DecoderLayout ParserCalls AuthenticationCalls ParserCallImages
  AuthenticationImages Invocation ParserDataMap)
open Discv5.Bucket.ARM64 (stack)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP)
open OnAddNode.ARM64 (Binding DecoderImages exclusive_write)
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : State} {images : Binding}

structure RecordHost (l : Layout) (base : Word) (d : DecoderLayout) (u : State) where
  images : DecoderImages d u
  aligned : (sitePC base (resumeSite .decode)).toNat % 4 = 0
  executable : u.mem.canExec (sitePC base (resumeSite .decode)) 4 = true
  separate : ∀ i < (ENRDecode.ARM64.Image.program d.base d.target).code.length,
    ¬l.stack.Contains (d.base + BitVec.ofNat 64 i) ∧ ¬l.scratch.Contains (d.base + BitVec.ofNat 64 i)
  buffers : ∀ a, d.scratch.Contains a ∨ d.out.Contains a ∨ d.stack.Contains a → ¬d.immutable a
  permissions : d.plan.Grants u.mem
  outside : ¬d.scope.protected (sitePC base (resumeSite .decode))
  parser : ParserCalls d.base d.target
  auth : AuthenticationCalls d.base d.target

theorem record_invocation (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i u.mem)
    (header : u.mem.read64 (arena l).base = 10240)
    (loan : RecordHost l base (deployment l base images) u) :
    ∃ c : Invocation (deployment l base images), c.cpu = u ∧ c.wire = i.record ∧ c.off = 24 := by
  let d := deployment l base images
  have loaded := loan.images
  have entry := decoder_buffers (images := images) site v work dec rawAt header loaded.code
    (fun a x fetch => loan.buffers a (.inr (x.symm)) (.inl fetch)) loan.separate
  have mapping (enough : 10240 ≤ d.scratch.bytes) : ParserDataMap d.scratch d.out (d.view u).mem :=
    ⟨fun a hit => (d.plan.read u.mem a).mpr (.inr (.inr ⟨enough,.inl hit⟩)),
     fun a hit => exclusive_write d.plan u.mem a (.inr ⟨enough,.inl hit⟩)
       (fun fetch => loan.buffers a (.inl hit) (.inl fetch)),
     fun a hit => (d.plan.read u.mem a).mpr (.inr (.inr ⟨enough,.inr hit⟩))⟩
  refine ⟨⟨u,24,i.record,⟨entry,mapping,loaded.parser,loaded.auth,?_⟩,loan.permissions,
    loan.parser,loan.auth,?_,?_,loan.buffers⟩,rfl,rfl,rfl⟩
  · rw [site.link]; exact loan.outside
  · rw [site.link]; exact loan.aligned
  · rw [site.link]; exact loan.executable

end Discv5.OnHandshake.ARM64
