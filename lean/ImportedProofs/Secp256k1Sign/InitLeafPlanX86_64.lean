import ImportedProofs.Secp256k1Sign.InitExpandAccessX86_64
import ImportedProofs.Secp256k1Sign.InitLeafAccessX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

structure LeafPlan (f : Frame) where
  link : LinkLayout
  space : Space f
  aligned : (f.sp - 8#64).toNat % 16 = 8
  config : OffLink f f.config 32
  output : OffLink f f.output 2096
  rejectPC : canonical (f.base + 67) = true
  leavePC : canonical (f.base + 353) = true

variable {s t u : Cpu} {f : Frame} {p : LeafPlan f} {e : Edge}

structure CopyLoan (p : LeafPlan f) (e : Edge) (s : Cpu) where
  g : Copy.X86_64.Grants
  access : Copy.X86_64.InitAccess g (invoke p.link f e s)

theorem CopyLoan.entry (r : CopyLoan p e s) (sitePC : At f s (site e)) :
    Copy.X86_64.Entry r.g (invoke p.link f e s) :=
  sitePC.copy_entry p.aligned r.access

abbrev CopyTrace := List Copy.X86_64.Observation

def CopyRun (_r : CopyLoan p e s) (len : Nat) (u : Cpu) (tr : CopyTrace) : Prop :=
  Copied len (invoke p.link f e s) u tr

structure ZeroLoan (p : LeafPlan f) (e : Edge) (s : Cpu) where
  g : Zero.X86_64.Grants
  access : Zero.X86_64.InitAccess g (invoke p.link f e s)

theorem ZeroLoan.entry (r : ZeroLoan p e s) (sitePC : At f s (site e)) :
    Zero.X86_64.Entry r.g (invoke p.link f e s) :=
  sitePC.zero_entry p.aligned r.access

abbrev ZeroTrace := List Zero.X86_64.Observation

def ZeroRun (_r : ZeroLoan p e s) (len : Nat) (u : Cpu) (tr : ZeroTrace) : Prop :=
  Zeroed len (invoke p.link f e s) u tr

end Discv5.Init.X86_64
