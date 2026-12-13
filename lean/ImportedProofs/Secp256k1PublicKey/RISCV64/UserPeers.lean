import ImportedProofs.Secp256k1PublicKey.RISCV64.UserSequence
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def wrapperTrace : List Op → CPU → List (Addr × List Access)
  | [], _ => []
  | op :: ops, s => (s.pc, op.accesses s) :: wrapperTrace ops (op.step s)

@[simp] theorem wrapperTrace_length (ops : List Op) (s : CPU) : (wrapperTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [wrapperTrace, List.length_cons, ih]

/-- Each intervening physical write is arbitrary outside the observed memory
and ordinary metadata exclusions. Retirement is the actual scalar Sail step. -/
inductive WrapperPeerExecution (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List (Addr × List Access) →
      RegisterMachine → Prop where
  | nil (m : RegisterMachine) : WrapperPeerExecution layout ordinary m [] [] m
  | cons {m s op mid out ast peer peers trace}
      (view : VirtualState layout (applyPeer m peer) s)
      (retired : stepScalar.run (applyPeer m peer) = .ok (some ast) mid)
      (decoded : callerInstruction (op.width, ast) = some op)
      (system : SystemRegistersAgree (applyPeer m peer) mid)
      (frame : RAMFrame layout.owned (applyPeer m peer) mid)
      (effects : NativeEffects (applyPeer m peer) mid)
      (rest : WrapperPeerExecution layout ordinary mid peers trace out) :
      WrapperPeerExecution layout ordinary m (peer :: peers) ((s.pc, op.accesses s) :: trace) out

private theorem keeps_permission (op : Op) (s : CPU) : SamePermission s (op.step s) := by
  intro p
  cases op with
  | core op => exact (Crypto.X25519.Invert.RISCV64.Op.permissions op s p).symm
  | orImmediate => rfl

structure CertifiedSite (base : Addr) (s : CPU) (op : Op) : Prop where
  located : ∃ off, Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) ∧
    s.pc = base + BitVec.ofNat 64 off
  loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base instructions
  even : s.pc.toNat % 2 = 0
  executable : s.mem.canExec s.pc 4 = true
  allowed : (op.accesses s).all (Access.permitted s.mem) = true

def WrapperCertified (base : Addr) : CPU → List Op → Prop
  | _, [] => True
  | s, op :: ops => CertifiedSite base s op ∧ WrapperCertified base (op.step s) ops

set_option maxRecDepth 16000 in
theorem wrapper_peer_execution {layout : TranslatedMemory} {ordinary : Addr → Prop} {base : Addr}
    {initial s : CPU} {entered m : RegisterMachine} {ops : List Op}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (ready : WrapperCertified base s ops)
    (stable : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = ops.length) :
    ∃ out, WrapperPeerExecution layout ordinary m peers (wrapperTrace ops s) out ∧
      VirtualState layout out (executeWrapper ops s) ∧ SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧
      SamePermission initial (executeWrapper ops s) := by
  induction ops generalizing s m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, .nil m, view, fun _ _ => rfl, RAMFrame.refl _ _, permissions⟩
    | cons => simp at ticks
  | cons op ops ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let resumed := applyPeer m peer
      have patched : VirtualState layout resumed s := applyPeer_view view peer
      have sys := applyPeer_sys m peer
      have mem := applyPeer_frame m peer
      have resident := stable.trans sys
      have h := ready.1
      obtain ⟨off, ⟨site⟩, pc⟩ := h.located
      obtain ⟨fetch, data⟩ := platform.ram resumed s resident permissions (metadata.trans mem) patched
      have nextProfile := platform.native _ (resident.trans (SystemRegistersAgree.setNextPC resumed (s.advance op.width).pc))
      obtain ⟨ast, step, retire, decoded, next, system, frame, effects⟩ :=
        wrapper_user_step site h.loaded pc patched (platform.native _ resident) nextProfile fetch (data _)
          h.even h.executable h.allowed
      have writes := frame_widen frame platform.ownsOrdinary
      have changed : SamePermission initial (op.step s) := fun p => (permissions p).trans (keeps_permission op s p)
      obtain ⟨out, rest, after, afterSystem, afterFrame, afterPermissions⟩ :=
        ih next ready.2 (resident.trans system) changed ((metadata.trans mem).trans writes) peers (by simpa using ticks)
      exact ⟨out, .cons patched retire decoded system frame effects rest, after,
        (sys.trans system).trans afterSystem, (mem.trans writes).trans afterFrame, afterPermissions⟩


open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def wrapperText (base : Addr) : Region := ⟨base, byteLength instructions⟩

set_option maxRecDepth 36000 in
private theorem nonempty_chunks : instructions.all (fun c => decide (0 < c.size)) = true := by
  decide +kernel

theorem CertifiedSite.in_text {base : Addr} {s : CPU} {op : Op}
    (h : CertifiedSite base s op) (valid : (wrapperText base).Valid) : (wrapperText base).Contains s.pc := by
  obtain ⟨off, ⟨site⟩, pc⟩ := h.located
  have member : site.bytes ∈ instructions :=
    (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have positive := of_decide_eq_true (List.all_eq_true.mp nonempty_chunks _ member)
  have size := congrArg byteLength site.partition
  have fit : off < (wrapperText base).bytes := by
    change off < byteLength instructions
    rw [site.address]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at size ⊢
    omega
  rw [pc]
  exact caller_region_contains_offset _ valid off fit

theorem WrapperCertified.first_return {base link : Addr} {ops : List Op} {s : CPU}
    (path : WrapperCertified base s ops) (valid : (wrapperText base).Valid)
    (outside : ¬ (wrapperText base).Contains link) :
    ∀ e ∈ wrapperTrace ops s, e.1 ≠ link := by
  induction ops generalizing s with
  | nil => simp [wrapperTrace]
  | cons op ops ih =>
    intro e hit
    rcases List.mem_cons.mp hit with rfl | tail
    · intro atLink
      exact outside (atLink ▸ path.1.in_text valid)
    · exact ih path.2 e tail

end Discv5.Imported.Secp256k1PublicKey.RISCV64
