import ImportedProofs.Secp256k1Sign.InitExpandAccessARM64
import ImportedProofs.Secp256k1Sign.InitLeafAccessARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

structure LeafPlan (f : Frame) where
  link : LinkLayout
  space : Space f
  aligned : f.sp.toNat % 16 = 0

variable {s t u : State} {f : Frame} {p : LeafPlan f} {e : Edge}

structure CopyLoan (p : LeafPlan f) (e : Edge) (s : State) : Prop where
  access : Copy.ARM64.InitAccess (invoke p.link f e s)

theorem CopyLoan.entry (r : CopyLoan p e s) (sitePC : At f s (site e)) :
    Copy.ARM64.Entry (invoke p.link f e s) :=
  sitePC.copy_entry p.aligned r.access

abbrev CopyTrace := List Copy.ARM64.Observation

def CopyRun (_r : CopyLoan p e s) (len : Nat) (u : State) (tr : CopyTrace) : Prop :=
  Copied len (invoke p.link f e s) u tr

structure ZeroLoan (p : LeafPlan f) (e : Edge) (s : State) : Prop where
  access : Zero.ARM64.InitAccess (invoke p.link f e s)

theorem ZeroLoan.entry (r : ZeroLoan p e s) (sitePC : At f s (site e)) :
    Zero.ARM64.Entry (invoke p.link f e s) :=
  sitePC.zero_entry p.aligned r.access

abbrev ZeroTrace := List Zero.ARM64.Observation

def ZeroRun (_r : ZeroLoan p e s) (len : Nat) (u : State) (tr : ZeroTrace) : Prop :=
  Zeroed len (invoke p.link f e s) u tr

end Discv5.Init.ARM64
