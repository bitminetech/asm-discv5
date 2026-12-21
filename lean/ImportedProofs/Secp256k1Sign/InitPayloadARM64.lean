import ImportedProofs.Secp256k1Sign.InitSetterARM64
import ImportedProofs.Secp256k1Sign.InitEndpoint

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (window Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {s t : State}

variable {m n : Arm64.Memory} {c : Config} {d : Fn} {xs : List EntrySet.Entry}

variable {pool root a : Address}

theorem id_payload (text : Pool s.mem.read8 pool)
    (key : (keyLoan s).base = pool) (nk : (keyLoan s).size = 2)
    (value : (valueLoan s).base = pool + 2) (nv : (valueLoan s).size = 2) :
    input s = idEntry := by
  rw [input,key,nk,value,nv,field_read,field_read]
  exact text.id

theorem secp_payload (text : Pool s.mem.read8 pool)
    (key : (keyLoan s).base = pool + 24) (nk : (keyLoan s).size = 9)
    (value : (valueLoan s).base = root + 32) (nv : (valueLoan s).size = 33)
    (h : PartialTable m root c d xs) (ok : c.scalar = some d)
    (same : Same (window s.mem.read8 root) (stateAt m root)) :
    input s = publicEntry d := by
  rw [input,key,nk,value,nv,field_read,field_read]
  exact text.secp h ok same

open Discv5.SetEndpoint.ARM64 (ipBytes requestedEntries family port endpointRegion)

theorem endpoint_payload
    (h : Endpoint s.mem.read8 (endpointRegion s).base (family s) (port s) c) :
    requestedEntries s = c.writes := by
  have ip (n : Nat) : ipBytes s n = RecordBuild.Change.ipField s.mem.read8 (endpointRegion s).base n := by
    apply Vector.ext
    intro j hj
    simp [ipBytes,RecordBuild.Change.ipField]
  simp only [requestedEntries,ip]
  exact h.entries

end Discv5.Init.ARM64
