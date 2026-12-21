import ImportedProofs.Secp256k1Sign.InitLeafARM64
import ImportedProofs.Secp256k1Sign.InitNestedARM64

namespace Discv5.Init.ARM64.Build

open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.ARM64 (statePtr)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 4000000

theorem Call.Scheduled.resume {s v : State} {f : Frame} {l : LinkLayout}
    {base} {x : Input} {a : Call l base x}
    {e : a.Environment} {tick tr xs} {c : Config} {d : Fn}
    (h : At f s (site .build)) (arg : s.readReg64 .x0 = f.stage) (invokeEq : a.cpu = invoke l f .build s)
    (run : a.Scheduled e tick v tr xs) (pub : Published a v)
    (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Same (stateAt a.cpu.mem f.stage) (Init.stage c d)) :
    let t := runDecoded RecordBuild.ARM64.leave v
    After f .build t ∧ Built c (t.readReg64 .x0) (stateAt t.mem f.stage) := by
  obtain ⟨ts,fields,more,obs,seen,_⟩ := run.1
  obtain ⟨_,⟨abi,platform⟩,_⟩ := seen.guarantees a.loans.resources
  have ptr : statePtr a.cpu = f.stage := by
    rw [invokeEq]
    exact arg
  have data := pub.result ok input secret (ptr.symm ▸ bytes)
  rw [ptr] at data
  refine ⟨?_,data⟩
  rw [invokeEq] at abi
  exact ⟨⟨abi.live,abi.stack.trans h.stack,(abi.registers 2).trans h.config,
    (abi.registers 3).trans h.stage,(abi.registers 4).trans h.output⟩,abi.pc.trans (h.link (l := l))⟩

end Discv5.Init.ARM64.Build
