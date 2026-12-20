import ImportedProofs.Secp256k1Sign.RecordPublishEntryARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

variable {initial : State} {signer : State}


structure AfterAssets (l : LinkLayout) (base state work : Address) (mem : Memory) : Prop where
  header : HeaderAsset l base work .record mem
  octets : OctetAsset l base work mem
  body : BodyAsset l base work .record mem
  publication : PublicationAssets l base state work mem
  buffer : BufferAccess work mem

theorem AfterAssets.updated {n : Memory} (h : AfterAssets l base state work m)
    (step : RecordBuild.Stable work 2032 96 m n) : AfterAssets l base state work n :=
  ⟨h.header.updated step,h.octets.updated step,h.body.updated step,h.publication.updated step,
    h.buffer.updated step⟩

theorem AfterAssets.octet_entry (h : AfterAssets l base state work s.mem)
    (room : SignSpace state work 2032) (small : (payload x).length ≤ 233)
    (first : ListRun l base state work .record x s t xs) :
    SignatureWindow state work (signatureCall l t) := by
  have step := h.updated (widen_local (first.local_write small) room (by intro no;contradiction))
  have pc : t.pc = base + 0xdc := by rw [first.pc,first.start,BitVec.add_assoc];rfl
  exact step.buffer.signature_window step.octets room pc first.stack first.done.restored.2.2.1

theorem AfterAssets.body_entry (h : AfterAssets l base state work s.mem)
    (room : SignSpace state work 2032)
    (first : ListRun l base state work .record x s t xs)
    (second : Sealed l base state work x sk m sig t u ys) :
    CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base .record u) := by
  have pc : t.pc = base + 0xdc := by rw [first.pc,first.start,BitVec.add_assoc];rfl
  obtain ⟨_,_,_,mem,_⟩ := signature_args l pc
  have fieldStep := second.called.local_write
  rw [signatureCall,mem] at fieldStep
  have step := h.updated (widen_local ((first.local_write second.fits).trans fieldStep) room
    (by intro no;contradiction))
  exact step.buffer.body step.body room second.pc second.stack second.called.done.restored.2.2.1

theorem Resumption.tail (h : Resumption base (statePtr initial) x sk m initial signer s)
    (room : SignSpace (statePtr initial) (workPtr initial) 2032)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (assets : s.readReg64 .x0 = 0 → AfterAssets l base (statePtr initial) (workPtr initial) s.mem) :
    ∃ out observed, RecordTail l base (statePtr initial) (workPtr initial) x sk m s out observed ∧
      ExitPoint base (statePtr initial) (workPtr initial) x sk m out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) false s.mem out.mem := by
  by_cases ok : s.readReg64 .x0 = 0
  · have ready := assets ok
    exact h.complete room.toSpace
      (ready.buffer.header ready.header room (h.success ok).1 h.top h.live)
      (fun _ _ first => ready.octet_entry room h.result.fits first)
      (fun _ _ _ _ _ first second => ready.body_entry room first second) off ready.publication.length
      (fun _ _ _ _ _ _ _ run fit => ready.publication.loan ready.buffer room run fit)
  · obtain ⟨exit,saved⟩ := h.failed ok
    exact ⟨s,none,.failed ok,exit,saved,Update.refl _ _⟩

end Discv5.RecordBuild.ARM64
