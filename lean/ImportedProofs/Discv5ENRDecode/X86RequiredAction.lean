import ImportedProofs.Discv5ENRDecode.X86ScanPath

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

def FieldRun (base : Val) (layout : LinkLayout) (a : Authority) (s t : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (value : Record) (effect : Action) (events : List ScanEvent) : Prop :=
  ∃ u, ScanPath base layout a t u 130 events ∧ ScanState s u a off wire rows ∧
    u.regs.get .r15 = t.regs.get .r15 ∧ fieldEffect s off wire value t.mem u.mem effect ∧
    u.rip = if effect = .reject then base + 1158#64 else base + 886#64

theorem ScanState.do_identity (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 575#64) :
    FieldRun base layout a s t off wire rows value (if validIdentity wire value then .identity else .reject)
      ((identityEvents base (localBase s) (keyAddress s off value) wire value).map ScanEvent.scalar) := by
  obtain ⟨_, u, run, identityEq, state, cursor, branch⟩ := r.identity_branch ctx.mapping.toCountRights ctx.table
    ctx.input ctx.output ctx.names pc img.parent img.table args fit ctx.small
  rw [← identityEq]
  rcases branch with ⟨yes, done, mem⟩ | ⟨no, bad, mem⟩
  · rw [if_pos yes]; exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, done⟩
  · rw [if_neg no]; exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, bad⟩

noncomputable def secpEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat) (value : Record) :=
  let first := blockEvents base .at852 {}
  if value.length = 33 then
    (first ++ blockEvents base .at862 {}).map ScanEvent.scalar ++
      (copyEvents base (localBase s) (keyAddress s off value) (compressedPtr s) layout .key 33 ++
        (blockEvents base .at880 {rsp := localBase s}).map ScanEvent.scalar)
  else first.map ScanEvent.scalar

theorem ScanState.do_secp (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 852#64) :
    FieldRun base layout a s t off wire rows value (if value.length = 33 then .secp else .reject)
      (secpEvents base layout s off value) := by
  obtain ⟨u, state, cursor, branch⟩ := r.secp_branch ctx.mapping ctx.copy ctx.table ctx.output
    ctx.input ctx.valid pc img.parent img.copy args fit ctx.small
  rcases branch with ⟨no, bad, mem, _, run, firstEq⟩ | ⟨yes, done, v, z, _, _, _, first, mem, regs, call, last, firstEq, callEq, lastEq, f, data, result⟩
  · simp only [secpEvents, if_neg no]
    rw [← firstEq]
    exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, bad⟩
  · simp only [secpEvents, if_pos yes]
    rw [← firstEq, ← callEq, ← lastEq]
    have prior := Edge.key.output regs ctx.mapping.toClearRights
    rw [mem] at prior
    exact ⟨u, .relax (.trans (.parent first) (.trans (.copy call) (.parent last))) (by decide), state, cursor,
      ⟨z.mem, _, f, prior, call.changes, data, result⟩, done⟩

end Discv5.ENRDecode.X86_64
