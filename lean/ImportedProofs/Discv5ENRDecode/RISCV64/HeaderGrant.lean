import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderRun
import ImportedProofs.Discv5ENRDecode.RISCV64.ScratchRun

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

namespace HeaderCall
open Discv5.RLPHeader.RISCV64 (Entry Completed output pointer inputValue tag link textRegion
  Kept LinuxBoundary callTrace Granted OutputBacking)
open Discv5.RLPHeader.RISCV64.Scheduled (Authority PreservesSlots Run text_offset)
open Discv5.StoreBE.RISCV64 (Placement outputMemory outputMemory_get virtualMemory)
open Discv5.RLPHeader (ethlibReference ethlibReference_eq)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)
variable {p : Placement} {serial : RegisterMachine}

def span (s : CPU) (n : Nat) : Discv5.Baseline.Region := ⟨scratchPtr s 72, n⟩

structure Mapping (layout : TranslatedMemory) (ram : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (start : RegisterMachine) (s : CPU) : Prop where
  address : ∀ a, p.physical a = layout.backing a
  ordinary : ∀ a, ram a → p.ordinary a
  text : ∀ a, (textRegion (headerAddress linked)).Contains a → layout.observed a
  data : ∀ a, (span s 2).Contains a → layout.observed a
  owns : ∀ a, (span s 2).Contains a → layout.owned (layout.backing a)
  exclusive : ∀ a, (span s 2).Contains a → ∀ b, layout.observed b →
    layout.backing b = layout.backing a → b = a
  image : ∀ i, i < Discv5.RLPHeader.Image.riscv64Bytes.length →
    s.mem.read8 (headerAddress linked + BitVec.ofNat 64 i) = Discv5.RLPHeader.Image.riscv64Bytes[i]!
  exec : s.mem.canExec (headerAddress linked) 68 = true
  continuation : p.executable (resumePC linked 934)
  boundary : ∀ m, SystemRegistersAgree start m → RAMFrame ram start m →
    ∀ n, n ≤ 2 → LinuxBoundary p m (textRegion (headerAddress linked)) (span s n)

structure Arguments (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (m : RegisterMachine) : Prop where
  dest : pointer m = scratchPtr s 72
  length : inputValue m = BitVec.ofNat 64 (contentSize input.bytes rows)
  kind : tag m = 192#64
  ra : link m = resumePC linked 934

theorem params (args : HeaderArgs linked s input rows u) (view : VirtualState layout m u) :
    Arguments linked s input rows m := by
  constructor <;> simp only [pointer, inputValue, tag, link, x10_of_view view.regs,
    x11_of_view view.regs, x12_of_view view.regs, x1_of_view view.regs, Option.getD_some,
    args.pointer, args.len, args.base, args.link]

theorem Arguments.bytes (a : Arguments linked s input rows m) :
    ethlibReference (inputValue m) (tag m) = contentHeader input.bytes rows := by
  rw [a.length, a.kind]; rfl

theorem Arguments.region (a : Arguments linked s input rows m) :
    output m = span s (headerSize input.bytes rows) := by
  have valid : Discv5.RLPHeader.ValidBase (tag m) := .inr a.kind
  unfold output Discv5.RLPHeader.RISCV64.result
  rw [a.dest, ← ethlibReference_eq _ _ valid, a.bytes]
  rfl

theorem Arguments.inside (a : Arguments linked s input rows m) (small : input.bytes.size ≤ 300)
    {x : Addr} (h : (output m).Contains x) : (span s 2).Contains x := by
  rw [a.region] at h
  exact ⟨h.1, h.2.trans_le (Nat.add_le_add_left (header_size small) _)⟩

theorem geometry (linked : LinkedImage) :
    (textRegion (headerAddress linked)).Valid ∧ (headerAddress linked).toNat % 4 = 0 ∧
    (resumePC linked 934).toNat % 2 = 0 ∧
    ¬(textRegion (headerAddress linked)).Contains (resumePC linked 934) := by
  unfold Discv5.Baseline.Region.Valid Discv5.Baseline.Region.Contains
  cases linked <;> decide +kernel

theorem Mapping.authority (g : Mapping layout ram p linked start s)
    (a : Arguments linked s input rows m) (small : input.bytes.size ≤ 300) :
    Authority layout ram p (headerAddress linked) m := by
  refine ⟨g.ordinary, ?_, ?_⟩
  · intro w i hi
    rw [g.address]
    exact w.apart _ (g.text _ (text_offset (geometry linked).1 (hi.trans_le (by decide))))
  · intro w x hx
    rw [g.address]
    exact w.apart _ (g.data _ (a.inside small hx))

end HeaderCall

end Discv5.ENRDecode.RISCV64
