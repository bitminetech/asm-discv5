import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.InitNestedRISCV64

namespace Discv5.Init.RISCV64.Build

open Crypto.RISCV64 (CPU)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.RISCV64 (statePtr)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 4000000

theorem Call.Scheduled.resume {s v : CPU} {f : Frame} {l : LinkLayout}
    {layout p} {x : Input} {a : Call l layout p x}
    {e : a.Environment} {tick out tr} {c : Config} {d : Fn}
    (h : At f s (site .build)) (arg : s.reg 10 = f.stage) (invokeEq : a.cpu = invoke l f .build s)
    (run : a.Scheduled e tick v out tr) (pub : Published a v)
    (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Same (stateAt a.cpu.mem f.stage) (Init.stage c d)) :
    let t := RecordBuild.RISCV64.exitState v
    After f .build t ∧ Built c (t.reg 10) (stateAt t.mem f.stage) := by
  obtain ⟨ts,fields,more,obs,seen,_⟩ := run.1
  obtain ⟨_,⟨view,abi,platform⟩,_⟩ := seen.guarantees (a.entry e)
  have ptr : statePtr a.cpu = f.stage := by
    rw [invokeEq]
    rw [← arg]
    simp (config := {decide := true}) [statePtr,invoke,entryState,CPU.put,CPU.reg]
  have data := pub.result ok input secret (ptr.symm ▸ bytes)
  rw [ptr] at data
  refine ⟨?_,data⟩
  rw [invokeEq] at abi
  have fixed := h.invoke_fixed (l := l)
  exact ⟨⟨abi.stack.trans fixed.stack,(abi.saves (9,16) (by decide)).trans fixed.config,
    (abi.saves (18,24) (by decide)).trans fixed.stage,
    (abi.saves (19,32) (by decide)).trans fixed.output⟩,abi.continuation.trans (h.link (l := l))⟩

end Discv5.Init.RISCV64.Build
