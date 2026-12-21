import ImportedProofs.Secp256k1Sign.InitExpandAccessRISCV64
import ImportedProofs.Secp256k1Sign.InitLeafAccessRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (Projected projection)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

structure LeafPlan (f : Frame) where
  link : LinkLayout
  space : Space f
  aligned : f.sp.toNat % 16 = 0
  layout : TranslatedMemory
  copy : Copy.RISCV64.Placement
  zero : StoreBE.RISCV64.Placement
  ordinary : Address → Prop
  copyMap : copy.physical = layout.backing
  zeroMap : zero.physical = layout.backing
  config : Visible layout f.config 32
  stage : Visible layout f.stage 2096
  output : Visible layout f.output stateSize
  distinct : SeparateKey copy.physical f.stage
  apart : ApartTail zero.physical f.output

theorem LeafPlan.front {f : Frame} (p : LeafPlan f) : Visible p.layout f.output 2096 :=
  fun i hi => p.output i (Nat.lt_trans hi (by decide))

variable {s t u : CPU} {f : Frame} {p : LeafPlan f} {e : Edge}

structure CopyLoan (p : LeafPlan f) (e : Edge) (s : CPU) where
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f e s)
  access : Copy.RISCV64.InitAccess p.copy (f.target p.link e) m

theorem CopyLoan.entry (r : CopyLoan p e s) (sitePC : At f s (site e)) :
    Copy.RISCV64.Entry p.copy (f.target p.link e) r.m :=
  sitePC.copy_entry p.aligned r.view r.access

abbrev CopyTrace := List Copy.RISCV64.Access

def CopyRun (r : CopyLoan p e s) (len : Nat) (u : CPU) (tr : CopyTrace) : Prop :=
  ∃ last, Copied len p.copy (f.target p.link e) r.m last tr ∧
    Projected p.layout p.copy.ordinary r.m last (invoke p.link f e s) ∧
    u = projection p.layout last (invoke p.link f e s)

structure ZeroLoan (p : LeafPlan f) (e : Edge) (s : CPU) where
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f e s)
  access : Zero.RISCV64.InitAccess p.zero p.ordinary (f.target p.link e) m

theorem ZeroLoan.entry (r : ZeroLoan p e s) (sitePC : At f s (site e)) :
    Zero.RISCV64.Entry p.zero p.ordinary (f.target p.link e) r.m :=
  sitePC.zero_entry p.aligned r.view r.access

abbrev ZeroTrace := List Zero.RISCV64.Access

def ZeroRun (r : ZeroLoan p e s) (len : Nat) (u : CPU) (tr : ZeroTrace) : Prop :=
  ∃ last, Zeroed len p.zero (f.target p.link e) r.m last tr ∧
    Projected p.layout p.ordinary r.m last (invoke p.link f e s) ∧
    u = projection p.layout last (invoke p.link f e s)

end Discv5.Init.RISCV64
