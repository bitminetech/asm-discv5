import ImportedProofs.Secp256k1Sign.InitSeedRISCV64
import ImportedProofs.Secp256k1Sign.InitHashEntryRISCV64

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry outputBacking Kept)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure InitWrapperGeometry (which : LinkedImage) (base : Addr) (s : CPU) : Prop where
  frame : PrefixGeometry s
  image : WrapperLoaded which base s.mem
  executable : s.mem.canExec base (_root_.Discv5.Reseed.RISCV64.image which).length = true
  fit : base.toNat + (_root_.Discv5.Reseed.RISCV64.image which).length ≤ 2^64
  aligned : base.toNat % 4 = 0
  keySeparate : initialStackSeparate s

end Discv5.Reseed.RISCV64

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (memoryBytes32)

structure InitReseedEntry (layout : TranslatedMemory) (p : CopyLayout) (which : LinkedImage)
    (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  geometry : InitWrapperGeometry which base s
  decode : VirtualSHAPlatform layout m s
  copy : CopyGrant layout p which base s m
  shaLoaded : ImageLoaded (shaBase which base) s.mem
  shaPrefixProtected : ∀ i < Crypto.RISCV64.image.size, ∀ a ∈ prefixData s,
    ¬writesAddress (shaBase which base + BitVec.ofNat 64 i) a
  shaCopyProtected : ∀ entered, VirtualState layout entered (copyEntered which base s) →
    ∀ i < Crypto.RISCV64.image.size,
      ¬ Discv5.Copy.RISCV64.outputBacking p entered
        (layout.backing (shaBase which base + BitVec.ofNat 64 i)).toNat
  shaEven : (shaBase which base).toNat % 2 = 0
  returnEven : (s.reg 1).toNat % 2 = 0
  sha : ∀ state, state.pc = shaBase which base →
    state.reg 2 = frame s → state.reg 10 = frame s + 112#64 → state.reg 11 = key s →
    state.reg 1 = base + 90#64 → SamePermission s state → KeepsEager s.mem state.mem →
    ImageLoaded (shaBase which base) state.mem → SHAAdmission (shaBase which base) state
  restore : ∀ child, SHAAdmission (shaBase which base) child →
    child.reg 2 = frame s → child.reg 11 = key s → RestoreGrant which base s child

end Discv5.Reseed.RISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.RISCV64

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

def reseedImage : LinkLayout → LinkedImage
  | .linuxNode => .node
  | .linuxRunner => .runner

theorem reseed_copy (l : LinkLayout) (f : Frame) :
    copyBase (reseedImage l) (f.target l .reseed) = f.target l .secret := by
  cases l <;> simp only [copyBase,Frame.target,BitVec.add_assoc] <;> rfl

theorem SeedSite.loan {layout p m ordinary} (_h : SeedSite f s c d)
    (view : VirtualState layout m (invoke l f .reseed s))
    (a : InitReseedEntry layout p (reseedImage l) (f.target l .reseed) (invoke l f .reseed s) m)
    (peers : ReseedPeerEntry layout ordinary p (reseedImage l) (f.target l .reseed) (invoke l f .reseed s) m)
    (footprint : SeedFootprint layout (invoke l f .reseed s)) :
    Reseeding.Entry layout ordinary p (reseedImage l) (f.target l .reseed) (invoke l f .reseed s) m := by
  have pc : (invoke l f .reseed s).pc = f.target l .reseed := rfl
  have first : ReseedEntry layout p (reseedImage l) (f.target l .reseed) (invoke l f .reseed s) m :=
    ⟨{a.geometry with pc := pc},a.decode,view,a.copy,a.shaLoaded,a.shaPrefixProtected,a.shaCopyProtected,
      a.shaEven,a.returnEven,a.sha,a.restore⟩
  exact ⟨first,peers,footprint⟩

end Discv5.Init.RISCV64
