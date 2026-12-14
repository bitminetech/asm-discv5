import ImportedProofs.Discv5PacketDecode.RISCV64.IVStage

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.RISCV64 (TranslatedMemory read64_of_bytes)
open Discv5.MessageDecrypt.RISCV64 (CopyResult copyPreserved)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

theorem cell_of_readable {before after : Memory} {p : Addr}
    (readable : before.canRead p 1 = true)
    (perm : after.rawPerm p = before.rawPerm p)
    (byte : after.read8 p = before.read8 p) :
    after.cells p = before.cells p := by
  have present : before.rawPerm p ≠ none := by
    intro missing
    have reduced : before.perm p = none := by
      cases h : before.cells p with
      | none => simp [Arm64.Memory.perm, h]
      | some cell =>
        rcases cell with ⟨permission, value⟩
        cases permission with
        | none => simp [Arm64.Memory.perm, h]
        | some x => simp [Arm64.Memory.rawPerm, h] at missing
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, reduced] at readable
  cases h : before.cells p with
  | none => exact False.elim (present (by simp [Arm64.Memory.rawPerm, h]))
  | some source =>
    rcases source with ⟨permission, value⟩
    cases next : after.cells p with
    | none =>
      exact False.elim (present ((by simp [Arm64.Memory.rawPerm, next] : after.rawPerm p = none) ▸ perm.symm))
    | some dest =>
      rcases dest with ⟨q, b⟩
      have permissions : q = permission := by simpa [Arm64.Memory.rawPerm, next, h] using perm
      have data : b = value := by simpa [Arm64.Memory.read8, next, h] using byte
      simp [permissions, data]

theorem CopyResult.preserved_register {linked : LinkedImage} {offset : Nat} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {args out : CPU} {ready final : RegisterMachine}
    (result : CopyResult (copyProfile linked) layout ordinary (enteredState linked offset args) out ready final)
    (r : Reg) (saved : r ∈ copyPreserved) (notLink : r ≠ 1#5) :
    out.reg r = args.reg r :=
  (result.logicalRegister r saved).trans (entered_reg linked offset args r notLink)

theorem iv_copy_outside {linked : LinkedImage} {s out : CPU} {packet : ByteList}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {ready final : RegisterMachine}
    (args : (initialIVState linked s packet.bytes.size).reg 10 = s.reg 12)
    (n : (initialIVState linked s packet.bytes.size).reg 12 = 16#64)
    (valid : (headerBuffer s).Valid)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 68 (initialIVState linked s packet.bytes.size)) out ready final)
    (p : Addr) (apart : ¬ (headerBuffer s).Contains p) :
    out.mem.read8 p = (initialIVState linked s packet.bytes.size).mem.read8 p := by
  apply result.outside
  intro i inside
  rw [entered_reg _ _ _ 12 (by decide), n] at inside
  rw [entered_reg _ _ _ 10 (by decide), args]
  intro eq
  apply apart
  rw [eq]
  exact caller_region_contains_offset (headerBuffer s) valid i
    (by change i < 1064; change i < 16 at inside; omega)

theorem iv_copy_next {linked : LinkedImage} {s out : CPU} {packet : ByteList} {node : NodeId}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {ready final : RegisterMachine}
    (entry : Entry linked s packet node) (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 68 (initialIVState linked s packet.bytes.size)) out ready final)
    (raw : ∀ a, out.mem.rawPerm a = (initialIVState linked s packet.bytes.size).mem.rawPerm a) :
    (out.reg 21).toNat = packet.bytes.size ∧ out.reg 2 = frameBase s ∧
    out.reg 20 = s.reg 10 + BitVec.ofNat 64 packet.offset ∧
    WrapperLoaded linked (linkedAddress linked) out.mem ∧
    out.mem.canExec (linkedAddress linked) fetchExtent = true ∧
    EncodedByteList out.mem (s.reg 10) packet ∧
    (∀ p, (savedBuffer s).Contains p → out.mem.cells p = (saveMemory s).cells p) := by
  let args := initialIVState linked s packet.bytes.size
  obtain ⟨path, _, memory, dest, _, count, payload, stack, n, _⟩ := initial_iv entry size
  have outside := iv_copy_outside dest count entry.headerAccess.valid result
  have preserved (p : Addr) (away : ¬ (headerBuffer s).Contains p) (read : s.mem.canRead p 1 = true) :
      out.mem.cells p = (saveMemory s).cells p := by
    rw [← show args.mem = saveMemory s from memory]
    exact cell_of_readable (path.read_carry p 1 read) (raw p) (outside p away)
  have sizeBound : packet.size ≤ packet.size := Nat.le_refl _
  have enc := (saved_input entry).preserved entry.packetLayout sizeBound entry.packetAccess.valid
    (fun p inside => preserved p (fun atHeader => entry.exclusive p (.inl atHeader) (.inl inside))
      (entry.packetAccess.bytes p inside))
  have loaded : WrapperLoaded linked (linkedAddress linked) out.mem := by
    intro i fit
    have small : i < fetchExtent := by rw [image_extent] at fit; exact Nat.lt_trans fit (by decide)
    have a := caller_region_contains_offset (imageRegion linked) (image_fits linked) i small
    have away : ¬ (headerBuffer s).Contains (linkedAddress linked + BitVec.ofNat 64 i) :=
      fun atHeader => entry.exclusive _ (.inl atHeader) (.inr (.inr (.inr (.inr (.inl a)))))
    have original := setup_loaded entry i fit
    rw [(setup_shape linked s).2.2.2.2.2.2.2] at original
    exact (outside _ away).trans ((congrArg (fun mem : Memory => mem.read8 _) memory).trans original)
  exact ⟨(congrArg BitVec.toNat (CopyResult.preserved_register result 21 (by decide) (by decide))).trans n,
    (CopyResult.preserved_register result 2 (by decide) (by decide)).trans stack,
    (CopyResult.preserved_register result 20 (by decide) (by decide)).trans payload, loaded,
    (Discv5.Reseed.RISCV64.sameExec (fun a => (path.permissions a).trans (result.permission a)) _ _).trans
      entry.wrapperExec, enc, fun p inside => preserved p (fun h => entry.headerStack p ⟨h, saved_inside_stack entry inside⟩)
        (entry.stackAccess.bytes p (saved_inside_stack entry inside))⟩

end Discv5.PacketDecode.RISCV64
