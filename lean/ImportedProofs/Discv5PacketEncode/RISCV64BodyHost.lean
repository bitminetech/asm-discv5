import ImportedProofs.Discv5PacketEncode.RISCV64InitLists
import ImportedProofs.Discv5PacketEncode.RISCV64PlainRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Crypto.RISCV64.SailPort (SystemRegistersAgree)
open Discv5.Bucket.RISCV64 (word_regs)

variable {t : Machine}

structure BodyHost (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : Machine) : Prop where
  words : WordSite linked p base stop l f i text s
  copies : ∀ t, SystemRegistersAgree s t → RAMFrame p.ordinary s t →
    (∀ q, text q → (view p t).byteAt q = (view p s).byteAt q) →
    ∀ k : Segment, CopyHost linked p base t l f text (segmentTransfer k)

theorem BodyHost.transport (host : BodyHost linked p base stop l f i text s) (h : Ambient p s t)
    (frame : BodyFrame l f text (ramView p s) (ramView p t)) :
    BodyHost linked p base stop l f i text t := by
  have same (q : Address) (hit : text q) :
      (view p t).byteAt q = (view p s).byteAt q := frame.shared _ (.inl hit)
  exact ⟨host.words.transport h same,
    fun u sys ram code => host.copies u (h.system.trans sys) (h.ram.trans ram)
      (fun q hit => (code q hit).trans (same q hit))⟩

theorem Preparing.ambient (p : Placement) (run : Preparing s t) : Ambient p s t := by
  induction run with
  | start => exact .refl _ _
  | arg10 _ _ _ ih => exact ih.data _ .x10 _ (by decide)
  | arg11 _ _ _ ih => exact ih.data _ .x11 _ (by decide)
  | arg12 _ _ _ ih => exact ih.data _ .x12 _ (by decide)
  | arg13 _ _ _ ih => exact ih.data _ .x13 _ (by decide)
  | arg14 _ _ _ ih => exact ih.data _ .x14 _ (by decide)

theorem Preparing.same (run : Preparing s t) : t.mem = s.mem := by
  induction run <;> first | rfl | assumption

theorem Preparing.preserved (run : Preparing s t) : Preserved s t :=
  ⟨run.keeps .x9 (by decide),
    run.keeps .x18 (by decide),
    run.keeps .x19 (by decide),
    run.keeps .x20 (by decide),
    run.keeps .x21 (by decide),
    run.keeps .x22 (by decide),
    run.keeps .x23 (by decide),
    run.keeps .x24 (by decide)⟩

theorem BodyHost.preparing (host : BodyHost linked p base stop l f i text s)
    (u : Machine) (run : Preparing s u) : Ready linked p u base stop := by
  have same (q : Address) (_ : text q) : (view p u).byteAt q = (view p s).byteAt q := by
    change (u.mem[(p.physical q).toNat]?).getD 0 = (s.mem[(p.physical q).toNat]?).getD 0
    rw [run.same]
  exact (host.words.transport (run.ambient p) same).ready

theorem mask_list_length (sp len : Address) :
    let u := plainListState linked p s base sp len
    let v := maskListState linked p u base sp
    v.regs.get? .x5 = some (len - 16#64) := by
  simp [maskListState,maskList5,maskList4,maskList3,maskList2,maskList1,
    plainListState,plainList6,plainList5,plainList4,plainList3,plainList2,plainList1,
    storedWord,advanceData,read_put_other,word_regs,read_put]

theorem segment_rights (w : Workspace l f i text)
    (host : BodyHost linked p base stop l f i text s)
    (sp : s.regs.get? .x2 = some f.workingSP) (k : Segment) :
    CopyRights linked p base s (nativeRegion (k.inputOwner l f))
      (nativeRegion (k.outputOwner l f)) (segmentTransfer k) := by
  have here := host.words.host.current
  exact copy_rights w (host.copies _ (fun _ _ => rfl) (.refl _ _) (fun _ _ => rfl) k)
    here.site.unique sp here.data (.segment w k)

end Discv5.PacketEncode.RISCV64
