import ImportedProofs.Discv5ChallengeNew.RISCV64.TailRun

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

inductive Field where
  | sender | endpoint | protocol | nonce

def Field.index : Field → Fin 8
  | .sender => 0
  | .endpoint => 1
  | .protocol => 3
  | .nonce => 4

def Field.source (field : Field) (linked : LinkedImage) (s : CPU) : Region :=
  match field with
  | .sender => senderLoan s
  | .endpoint => endpointLoan s
  | .protocol => protocolLoan linked
  | .nonce => nonceLoan s

def Field.offset : Field → Nat
  | .sender => 0
  | .endpoint => 32
  | .protocol => 88
  | .nonce => 97

def Field.width : Field → Nat
  | .sender | .endpoint => 32
  | .protocol => 6
  | .nonce => 12

def Field.target (field : Field) (s : CPU) : Region :=
  ⟨s.reg 11 + BitVec.ofNat 64 field.offset, field.width⟩

def fieldBase (linked : LinkedImage) := copyBase (wrappedAddress linked)

structure CopyPlatform (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (initial : RegisterMachine) (copy : CopyMap) : Prop where
  mapping : ∀ a, copy.physical a = layout.backing a
  backing : ∀ a, ordinary a → copy.ordinary a
  executable : ∀ field : Field, copy.executable (resumePC linked field.index)
  ram : ∀ m, SystemRegistersAgree initial m → RAMFrame ordinary initial m → ∀ field : Field,
    LinuxBoundary copy m (codeRegion (fieldBase linked)) (field.source linked s) (field.target s)

def CopyImage (linked : LinkedImage) (s : CPU) : Prop :=
  ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    s.mem.read8 (fieldBase linked + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]

structure CopyArgs (linked : LinkedImage) (s t : CPU) (field : Field) : Prop where
  pc : t.pc = fieldBase linked
  link : t.reg 1 = resumePC linked field.index
  sp : t.reg 2 = frame s
  dst : t.reg 10 = (field.target s).base
  src : t.reg 11 = (field.source linked s).base
  size : (t.reg 12).toNat = field.width

theorem copy_layout (linked : LinkedImage) (field : Field) :
    (codeRegion (fieldBase linked)).Valid ∧ (fieldBase linked).toNat % 4 = 0 ∧
    Sail.BitVec.access (resumePC linked field.index) 0 = 0#1 ∧
    (fieldBase linked).toNat + 20 ≤ (resumePC linked field.index).toNat := by
  unfold Region.Valid
  cases linked <;> cases field <;> decide +kernel

theorem Field.member (field : Field) (linked : LinkedImage) (s : CPU) :
    field.source linked s ∈ dataLoans linked s ∧ (field.source linked s).size = field.width := by
  cases field <;> simp [source, dataLoans, width, senderLoan, endpointLoan, protocolLoan, nonceLoan]

theorem Field.bounds (field : Field) : field.offset + field.width ≤ 109 := by
  cases field <;> decide +kernel

theorem Field.region (field : Field) (fit : (slot s).Valid) :
    (field.target s).Valid ∧ ∀ a, (field.target s).Contains a → (slot s).Contains a := by
  change (s.reg 11).toNat + 136 ≤ 2^64 at fit
  have bound := field.bounds
  have base : (s.reg 11 + BitVec.ofNat 64 field.offset).toNat = (s.reg 11).toNat + field.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show field.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [target, slot, Region.Valid, Region.Contains, base]
  constructor
  · omega
  · intro a h
    omega

theorem copy_loaded (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (before : CallerState layout ordinary linked s initial m current) :
    CodeLoaded copy (fieldBase linked) m := by
  intro i
  have listed : codeRegion (fieldBase linked) ∈ readLoans linked s := by
    simp [readLoans, fieldBase, codeLoans]
  have loan := loanAt listed (copy_layout linked .sender).1 (i := i.val) (by exact i.isLt)
  obtain ⟨region, member, hit⟩ := loan
  have seen := entry.observes _ ⟨region, List.mem_append_left _ member, hit⟩
  unfold virtualMemory
  rw [platform.mapping]
  exact (before.native.ram _ seen).trans ((before.resources.readOnly _ ⟨region, member, hit⟩).trans (image i))

end Discv5.ChallengeNew.RISCV64
