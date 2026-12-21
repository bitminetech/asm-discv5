import ImportedProofs.Secp256k1Sign.InitPublishPairRISCV64

namespace Discv5.Zero.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (Placement pointer link)

structure InitAccess (layout : Placement) (ordinary : Address → Prop) (base : Address) (s : Machine) : Prop where
  env : LinuxBoundary layout ordinary s base
  loaded : CodeLoaded layout s base
  codeValid : (code base).Valid
  outputValid : (output s).Valid
  noOverlap : (code base).Disjoint (output s)
  aligned : base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : layout.executable (link s)
  returnSeparate : ¬(code base).Contains (link s)

end Discv5.Zero.RISCV64

namespace Discv5.Init.RISCV64
open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState)

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.zero_entry {f : Frame} {s : CPU} {l : LinkLayout} {e : Edge} {layout m p ordinary}
    (h : At f s (site e)) (aligned : f.sp.toNat % 16 = 0)
    (view : VirtualState layout m (invoke l f e s))
    (a : Discv5.Zero.RISCV64.InitAccess p ordinary (f.target l e) m) :
    Discv5.Zero.RISCV64.Entry p ordinary (f.target l e) m := by
  have pc : m.regs.get? .PC = some (f.target l e) := view.regs.pc
  have stack := (h.native_stack view).1
  have present {r : Option Addr} {v : Addr} (eq : r.map id = some v) : r = some (r.getD 0) := by
    rw [Option.map_id,id_eq] at eq
    rw [eq]
    rfl
  exact {a with
    starts := pc
    ptr := present (view.regs.gprs 10)
    len := present (view.regs.gprs 11)
    returnReg := present (view.regs.gprs 1)
    stack := ⟨f.sp,stack,aligned⟩}

end Discv5.Init.RISCV64

namespace Discv5.Copy.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

structure InitAccess (layout : Placement) (base : Address) (s : Machine) : Prop where
  loaded : CodeLoaded layout base s
  imageFit : (codeRegion base).Valid
  inputFit : (input s).Valid
  bufferDisjoint : (input s).Disjoint (output s)
  outputFit : (output s).Valid
  virtualDisjoint : (codeRegion base).Disjoint (output s)
  codeAligned : base.toNat % 4 = 0
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  linkExecutable : layout.executable (link s)
  returnOutside : ¬(codeRegion base).Contains (link s)
  ram : LinuxBoundary layout s (codeRegion base) (input s) (output s)

end Discv5.Copy.RISCV64

namespace Discv5.Init.RISCV64
open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState)

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.copy_entry {f : Frame} {s : CPU} {l : LinkLayout} {e : Edge} {layout m p}
    (h : At f s (site e)) (aligned : f.sp.toNat % 16 = 0)
    (view : VirtualState layout m (invoke l f e s))
    (a : Discv5.Copy.RISCV64.InitAccess p (f.target l e) m) :
    Discv5.Copy.RISCV64.Entry p (f.target l e) m := by
  have pc : m.regs.get? .PC = some (f.target l e) := view.regs.pc
  have stack := (h.native_stack view).1
  have present {r : Option Addr} {v : Addr} (eq : r.map id = some v) : r = some (r.getD 0) := by
    rw [Option.map_id,id_eq] at eq
    rw [eq]
    rfl
  exact {a with
    atEntry := pc
    outputRegister := present (view.regs.gprs 10)
    sourceRegister := present (view.regs.gprs 11)
    lengthRegister := present (view.regs.gprs 12)
    linkRegister := present (view.regs.gprs 1)
    stack := ⟨f.sp,stack,aligned⟩}

end Discv5.Init.RISCV64
