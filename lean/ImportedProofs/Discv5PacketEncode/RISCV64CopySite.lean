import ImportedProofs.Discv5PacketEncode.CopyRegions
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary)

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open Discv5.Copy.RISCV64 (Kept codeView)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

structure CopyPlatform (layout : Copy.RISCV64.Placement) (initial : Machine)
    (code : Region) (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a width,
    (width = 2 ∨ width = 4) → Span code a width → a.toNat % width = 0 →
    ReadAt (codeView layout s) s a (layout.physical a) width (.InstructionFetch ())
  inputRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, (packetScope l f text).protected a →
    ReadAt (codeView layout s) s a (layout.physical a) 1 (.Load .Data)
  addressUnmasked : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, (packetScope l f text).protected a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∃ status : Address, ∃ mode : SATPMode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  storeRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a,
    (packetScope l f text).exclusive a → OrdinaryByteWrite s a (layout.physical a)
  execGrant : ∀ a, code.Contains a → layout.executable a
  ordinary : ∀ a, (packetScope l f text).protected a → layout.ordinary (layout.physical a)

structure CopyHost (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) (k : Transfer) : Prop where
  aligned : Sail.BitVec.access (k.target linked base) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base k.site)) =
    .ok true (put s .nextPC (fallPC linked base k.site))
  parent : ∀ a, (callerCode base).Contains a → text a
  image : CodeLoaded (copyPlacement p) (copyPC base) (copyStart linked base k s)
  fit : (codeRegion (copyPC base)).Valid
  child : ∀ a, (codeRegion (copyPC base)).Contains a → text a
  codeAligned : (copyPC base).toNat % 4 = 0
  outside : ¬(codeRegion (copyPC base)).Contains (sitePC linked base k.resume)
  returnAligned : Sail.BitVec.access (sitePC linked base k.resume) 0 = 0#1
  returnExec : p.executable (sitePC linked base k.resume)
  read : ∀ a, text a → p.readable a
  ram : CopyPlatform (copyPlacement p) (copyStart linked base k s) (codeRegion (copyPC base)) l f text

theorem copy_rights (w : Workspace l f i text)
    (host : CopyHost linked p base s l f text k) (unique : UniqueBacking p l f text)
    (sp : s.regs.get? .x2 = some f.workingSP)
    (data : DataRights l f p.readable p.writable)
    (zones : CopyRegions l f text input output) :
    CopyRights linked p base s input output k := by
  have ram := host.ram
  have shared (q) (h : text q) : (packetScope l f text).protected q := .inl (.inl h)
  have apart (q b) (h : text q) (hit : output.Contains b) :
      (p.physical q).toNat ≠ (p.physical b).toNat := by
    intro eq
    have own := (zones.write b hit).1
    exact w.separate _ ((unique _ (shared q h) _ own eq).symm ▸ own) (.inl h)
  refine ⟨host.aligned,host.zca,⟨_,sp,w.stack.call_alignment.2.1⟩,host.image,host.fit,
    zones.write.outside w host.child,host.codeAligned,host.outside,host.returnAligned,host.returnExec,?_,
    fun q h b hit => apart q b (host.parent q h) hit⟩
  refine ⟨ram.user,ram.profile,ram.fetchRAM,
    fun t r m q h => ram.inputRAM t r m q (zones.read q h).1,
    fun t r m q h => ram.addressUnmasked t r m q (zones.read q h).1,ram.dataProfile,
    fun q h => data.protected host.read q (zones.read q h).1,
    fun t r m q h => ram.storeRAM t r m q (zones.write q h).1,ram.execGrant,
    fun q h => data.writable q (zones.write q h).1,
    fun q h => ram.ordinary q (shared q (host.child q h)),
    fun q h => ram.ordinary q (zones.read q h).1,
    fun q h => ram.ordinary q (.inr (zones.write q h).1),
    fun q b h hit eq => apart q b (host.child q h) hit (congrArg BitVec.toNat eq),?_,?_⟩
  · intro q b h hit eq
    have same := unique q (zones.read q h).1 b (zones.write b hit).1 (congrArg BitVec.toNat eq)
    exact zones.apart b (same ▸ h) hit
  · exact fun q b h hit eq => unique q (.inr (zones.write q h).1) b (zones.write b hit).1
      (congrArg BitVec.toNat eq)

end Discv5.PacketEncode.RISCV64
