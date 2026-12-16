import ImportedProofs.Discv5PacketEncode.RISCV64HeaderAccess
import ImportedProofs.Discv5PacketEncode.OwnedWord
import ImportedProofs.Discv5PacketEncode.RISCV64FinishClear
import ImportedProofs.Discv5PacketEncode.RISCV64Slots
import ImportedProofs.Discv5PacketEncode.RISCV64PublishSlot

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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord patch_word_frame patch_word_outside)
open Crypto.RISCV64.SailPort (SystemRegistersAgree)

variable {t : Machine} {addr : Address}

structure WordSite (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : Machine) : Prop where
  host : HeaderMappingStable linked p base stop l f i text s
  contiguous : ∀ a, OwnedWord l f a → ∀ k < 8, p.physical (a + BitVec.ofNat 64 k) =
    p.physical a + BitVec.ofNat 64 k
  ordinary : ∀ u, SystemRegistersAgree s u → RAMFrame p.ordinary s u →
    ∀ a, OwnedWord l f a → OrdinaryWordWrite u a (p.physical a)

theorem WordSite.ready (site : WordSite linked p base stop l f i text s) :
    Ready linked p s base stop :=
  site.host.current.fill _ .start

theorem WordSite.grant (site : WordSite linked p base stop l f i text s)
    (next : Address) (word : OwnedWord l f addr) : WordGrant p s next addr :=
  ⟨site.ordinary _ ((Ambient.refl p s).put_reg .nextPC next (by decide)).system
    (.same rfl) _ word,word.aligned⟩

theorem WordSite.transport (site : WordSite linked p base stop l f i text s)
    (h : Ambient p s t) (bytes : ∀ q, text q → (view p t).byteAt q = (view p s).byteAt q) :
    WordSite linked p base stop l f i text t :=
  ⟨fun u sys ram code => site.host u (h.system.trans sys) (h.ram.trans ram)
    (fun q on => (code q on).trans (bytes q on)),
   site.contiguous,fun u sys ram => site.ordinary u (h.system.trans sys) (h.ram.trans ram)⟩

theorem WordSite.store (site : WordSite linked p base stop l f i text s)
    (w : Workspace l f i text) (idx : SiteIndex) (value : Address) (word : OwnedWord l f addr) :
    let u := storedWord linked p base idx s addr value
    Ambient p s u ∧ WordSite linked p base stop l f i text u ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ Preserved s u := by
  let pc := fallPC linked base idx
  let z := put s .nextPC pc
  let u := storedWord linked p base idx s addr value
  have host := site.host.current.site
  have stable : Ambient p z (patchWord z (p.physical addr) value) := by
    refine ⟨fun _ _ => rfl,rfl,rfl,fun h => h,patch_word_frame ?_,rfl,rfl,rfl,rfl⟩
    intro k hk
    rw [← site.contiguous addr word k hk]
    exact host.ordinary _ (word.owned k hk)
  have prior := (Ambient.refl p s).put_reg .nextPC pc (by decide)
  have endState : Ambient p s u := (prior.trans stable).put_reg .PC pc (by decide)
  have keep (r : Register) (fixed : r ≠ .PC ∧ r ≠ .nextPC) :
      u.regs.get? r = s.regs.get? r := by
    unfold u storedWord
    rw [read_put_other _ _ _ _ fixed.1,Discv5.Bucket.RISCV64.word_regs,
      read_put_other _ _ _ _ fixed.2]
  refine ⟨endState,site.transport endState ?_,keep .x2 (by decide),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hit
    change ((patchWord z _ value).mem[(p.physical q).toNat]?).getD 0 =
      (z.mem[(p.physical q).toNat]?).getD 0
    rw [patch_word_outside]
    intro k hk eq
    rw [← site.contiguous addr word k hk] at eq
    have same := host.unique q (.inl (.inl hit)) _ (word.owned k hk) (congrArg BitVec.toNat eq)
    exact w.separate _ (word.owned k hk) (.inl (same ▸ hit))
  all_goals exact keep _ (by decide)

theorem WordSite.data (site : WordSite linked p base stop l f i text s)
    (pc : Address) (r : Register) (v : RegisterType r)
    (ok : r = .x5 ∨ r = .x6 ∨ r = .x17 ∨ r = .x25) :
    let u := advanceData s pc r v
    Ambient p s u ∧ WordSite linked p base stop l f i text u ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ Preserved s u := by
  have ambient := (Ambient.refl p s).data pc r v (by rcases ok with rfl | rfl | rfl | rfl <;> decide)
  refine ⟨ambient,site.transport ambient (fun _ _ => rfl),?_,?_⟩
  all_goals rcases ok with rfl | rfl | rfl | rfl <;>
    first | solve | simp [advanceData,read_put_other]
          | constructor <;> simp [advanceData,read_put_other]

end Discv5.PacketEncode.RISCV64
