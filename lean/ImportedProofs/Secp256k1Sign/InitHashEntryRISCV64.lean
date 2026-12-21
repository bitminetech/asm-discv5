import ImportedProofs.Secp256k1Sign.InitMountRISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure InitNativeEntry (layout : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (s : CPU) (native : RegisterMachine) : Prop where
  geometry : PrefixGeometry s
  stack : stackExtent s ≤ (s.reg 2).toNat
  returnEven : (s.reg 1).toNat % 2 = 0
  code : WrapperLoaded linked (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) 104 = true
  platform : PeerPlatform layout ordinary native s
  copy : PlatformCopy layout ordinary placement linked s native
  digest : RawDigestLoans layout ordinary linked s native
  outputObserved : ∀ i : Fin 32, layout.observed (s.reg 12 + BitVec.ofNat 64 i.val)
  owned : ∀ p, layout.owned p → physicalWritable layout s p

end Discv5.Hash.RISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.RISCV64
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashCallView_project)

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

variable {s : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

theorem hash_address (l : LinkLayout) :
    linkedAddress l + relative l .hash = wrappedAddress (IDSign.RISCV64.hashImage l) := by
  cases l <;> rfl

theorem HashSite.loan {layout m} {p : Copy.RISCV64.Placement} (h : HashSite f s c d)
    (base : f.base = linkedAddress l)
    (view : Reseed.RISCV64.VirtualState layout m (invoke l f .hash s))
    (a : InitNativeEntry (hashLayout layout (invoke l f .hash s)) p.ordinary p
      (IDSign.RISCV64.hashImage l) (hashCallView layout (invoke l f .hash s) (invoke l f .hash s)) m) :
    RecordBuild.RISCV64.HashEntry layout p (IDSign.RISCV64.hashImage l) (invoke l f .hash s) m := by
  have count := congrArg BitVec.toNat (h.args (l := l)).2.1
  have pc : (invoke l f .hash s).pc = wrappedAddress (IDSign.RISCV64.hashImage l) := by
    change f.base + relative l .hash = _
    rw [base,hash_address]
  exact {a with count := by change ((invoke l f .hash s).reg 11).toNat ≤ _;rw [count];decide
                pc := pc
                view := hashCallView_project view}

end Discv5.Init.RISCV64
