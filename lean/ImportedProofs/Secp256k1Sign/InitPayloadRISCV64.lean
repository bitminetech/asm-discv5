import ImportedProofs.Secp256k1Sign.InitSetterRISCV64
import ImportedProofs.Secp256k1Sign.InitEndpoint

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (window Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {s t : Machine} {p : Placement} {base : Address}

variable {m n : Arm64.Memory} {c : Config} {d : Fn} {xs : List EntrySet.Entry}

variable {pool root a : Address}

theorem id_payload (text : Pool (view p s).byteAt pool)
    (key : (keyLoan s).base = pool) (nk : (keyLoan s).size = 2)
    (value : (valueLoan s).base = pool + 2) (nv : (valueLoan s).size = 2) :
    input p s = idEntry := by
  rw [input,key,nk,value,nv]
  exact text.id

theorem secp_payload (text : Pool (view p s).byteAt pool)
    (key : (keyLoan s).base = pool + 24) (nk : (keyLoan s).size = 9)
    (value : (valueLoan s).base = root + 32) (nv : (valueLoan s).size = 33)
    (h : PartialTable m root c d xs) (ok : c.scalar = some d)
    (same : Same (window (view p s).byteAt root) (stateAt m root)) :
    input p s = publicEntry d := by
  rw [input,key,nk,value,nv]
  exact text.secp h ok same

open Discv5.SetEndpoint.RISCV64 (ipBytes requestedEntries family port endpointAddress)

theorem endpoint_payload
    (h : Endpoint (view p s).byteAt (endpointAddress s) (family p s) (port p s) c) :
    requestedEntries p s = c.writes := by
  exact h.entries

end Discv5.Init.RISCV64
