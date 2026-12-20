import ImportedProofs.Secp256k1Sign.RecordToSignerRISCV64
import ImportedProofs.Secp256k1Sign.RecordReturnPathRISCV64
import ImportedProofs.Secp256k1Sign.RecordSignRetireRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

def headBack (l : LinkLayout) (kind : Envelope) :=
  linkedAddress l + BitVec.ofNat 64 (listStart kind) + listWidth kind

def bodyBack (l : LinkLayout) (kind : Envelope) :=
  linkedAddress l + BitVec.ofNat 64 (bodyStart kind) + 8

def copyPC (l : LinkLayout) := linkedAddress l + relative l .publish

theorem helper_sites (l : LinkLayout) (kind : Envelope) :
    headPC l kind = headPC l .content ∧ bodyPC l kind = copyPC l ∧
    copyPC l = bodyPC l .content ∧ signaturePC l = bytePC l := by
  cases l <;> cases kind <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem header_site (l : LinkLayout) (kind : Envelope) :
    (headPC l kind).toNat % 4 = 0 ∧ (RLPHeader.RISCV64.textRegion (headPC l kind)).Valid ∧
    (headBack l kind).toNat % 2 = 0 ∧
    ¬(RLPHeader.RISCV64.textRegion (headPC l kind)).Contains (headBack l kind) := by
  cases l <;> cases kind <;> simp only [Region.Valid,Region.Contains] <;> decide +kernel

theorem copy_site (l : LinkLayout) :
    (codeRegion (copyPC l)).Valid ∧ (copyPC l).toNat % 4 = 0 ∧
    Sail.BitVec.access (linkedAddress l + 0xf8) 0 = 0#1 ∧
    ¬(codeRegion (copyPC l)).Contains (linkedAddress l + 0xf8) ∧
    ∀ kind, Sail.BitVec.access (bodyBack l kind) 0 = 0#1 ∧
      ¬(codeRegion (copyPC l)).Contains (bodyBack l kind) := by
  cases l <;> refine ⟨?_,?_,?_,?_,fun kind => ?_⟩
  all_goals try cases kind
  all_goals try simp only [Region.Valid,Region.Contains]
  all_goals decide +kernel

structure HelperImages (layout : TranslatedMemory) (l : LinkLayout) (initial : CPU) : Prop where
  seen : ∀ q, extraText l q → layout.observed q
  executable : ∀ q, extraText l q → (initial.mem.perm q).x = true
  header : ∀ i < RLPHeader.Image.riscv64Bytes.length,
    initial.mem.read8 (headPC l .content + BitVec.ofNat 64 i) = RLPHeader.Image.riscv64Bytes[i]!
  copy : ∀ i : Fin Copy.RISCV64.imageBytes.length,
    initial.mem.read8 (copyPC l + BitVec.ofNat 64 i.val) = Copy.RISCV64.imageBytes[i.val]

theorem HelperImages.read (h : HelperImages layout l initial)
    (ready : Ready layout p l initial entered s m) (os : LoopPlatform layout p l state work initial entered)
    (q : Addr) (hit : extraText l q) :
    Copy.RISCV64.virtualMemory p m q = initial.mem.read8 q := by
  change (m.mem[(p.physical q).toNat]?).getD 0 = _
  rw [os.mapping,ready.view.ram _ (h.seen q hit)]
  exact ready.extra q hit (h.executable q hit)

theorem HelperImages.list (h : HelperImages layout l initial)
    (ready : Ready layout p l initial entered s m) (os : LoopPlatform layout p l state work initial entered)
    (k : Envelope) : RLPHeader.RISCV64.CodeLoaded (storeLayout p) (headPC l k) m := by
  rw [(helper_sites l k).1]
  intro i fit
  have bound : RLPHeader.Image.riscv64Bytes.length ≤ 68 := by decide +kernel
  exact (h.read ready os _ (.inl (offset_in (header_site l .content).2.1
    (Nat.lt_of_lt_of_le fit bound)))).trans (h.header i fit)

theorem HelperImages.code (h : HelperImages layout l initial)
    (ready : Ready layout p l initial entered s m) (os : LoopPlatform layout p l state work initial entered) :
    Copy.RISCV64.CodeLoaded p (copyPC l) m := by
  intro i
  refine (h.read ready os _ (.inr ?_)).trans (h.copy i)
  change (codeRegion (bodyPC l .content)).Contains _
  rw [← (helper_sites l .content).2.2.1]
  have bound : Copy.RISCV64.imageBytes.length ≤ 20 := by decide +kernel
  exact offset_in (copy_site l).1 (Nat.lt_of_lt_of_le i.isLt bound)

end Discv5.RecordBuild.RISCV64
