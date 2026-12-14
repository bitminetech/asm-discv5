import ImportedProofs.Discv5ENRDecode.X86RequiredAction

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

def ipv4Events (base out ptr : Val) (len : Nat) :=
  let first := blockEvents base .at622 {}
  if len = 4 then first ++ blockEvents base .at632 {r8 := ptr, r12 := out} else first

theorem ScanState.do_ipv4 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 622#64) :
    FieldRun base layout a s t off wire rows value (if value.length = 4 then .ipv4 else .ignore)
      ((ipv4Events base (outputBase s) (keyAddress s off value) value.length).map ScanEvent.scalar) := by
  have small := ctx.small
  obtain ⟨first, state, ready, dest⟩ := r.ipv4_size pc img.parent ctx.mapping.code args (by omega)
  have firstEq : parentTrace Block.at622.ops t = blockEvents base .at622 {} := trace622 r.regs.live rfl pc
  split at dest
  next yes =>
    obtain ⟨last, final, _, done, mem⟩ := state.ip_finish ctx.mapping.toCountRights ctx.output dest
      (first.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent) ready (by omega)
    have lastEq : parentTrace Block.at632.ops (ipv4Size t) =
        blockEvents base .at632 {r8 := keyAddress s off value, r12 := outputBase s} :=
      trace632 state.regs.live rfl dest ready.payload state.regs.output
    simp only [ipv4Events, if_pos yes]
    rw [← firstEq, ← lastEq]
    exact ⟨_, .parent ⟨first.append last, by count_steps⟩, final, rfl, mem, done⟩
  next no =>
    simp only [ipv4Events, if_neg no]
    rw [← firstEq]
    exact ⟨_, .parent ⟨first, by count_steps⟩, state, rfl, rfl, dest⟩

def ipv6Events (base out ptr : Val) (len : Nat) :=
  let first := blockEvents base .at737 {}
  if len = 16 then first ++ blockEvents base .at747 {r8 := ptr, r12 := out} else first

theorem ScanState.do_ipv6 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 737#64) :
    FieldRun base layout a s t off wire rows value (if value.length = 16 then .ipv6 else .ignore)
      ((ipv6Events base (outputBase s) (keyAddress s off value) value.length).map ScanEvent.scalar) := by
  have small := ctx.small
  obtain ⟨first, state, ready, dest⟩ := r.ipv6_size pc img.parent ctx.mapping.code args (by omega)
  have firstEq : parentTrace Block.at737.ops t = blockEvents base .at737 {} := trace737 r.regs.live rfl pc
  split at dest
  next yes =>
    obtain ⟨last, final, _, done, mem⟩ := state.ip6_finish ctx.mapping.toCountRights ctx.output dest
      (first.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent) ready (by omega)
    have lastEq : parentTrace Block.at747.ops (ipv6Size t) =
        blockEvents base .at747 {r8 := keyAddress s off value, r12 := outputBase s} :=
      trace747 state.regs.live rfl dest ready.payload state.regs.output
    simp only [ipv6Events, if_pos yes]
    rw [← firstEq, ← lastEq]
    exact ⟨_, .parent ⟨first.append last, by count_steps⟩, final, rfl, mem, done⟩
  next no =>
    simp only [ipv6Events, if_neg no]
    rw [← firstEq]
    exact ⟨_, .parent ⟨first, by count_steps⟩, state, rfl, rfl, dest⟩

noncomputable def udpEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (value : Record) :=
  let ptr := keyAddress s off value
  let first := (udpCheckEvents base ptr wire value).map ScanEvent.scalar
  if canonicalPort wire value then
    first ++ (loadEvents base (localBase s) ptr layout .udp value.length ++
      (blockEvents base .at711 {r12 := outputBase s}).map ScanEvent.scalar)
  else first

theorem ScanState.do_udp (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 675#64) :
    FieldRun base layout a s t off wire rows value
      (if canonicalPort wire value then .port 88 2 else .ignore)
      (udpEvents base layout s off wire value) := by
  obtain ⟨u, state, cursor, done, branch⟩ := r.udp_branch ctx.mapping ctx.load ctx.table ctx.output
    ctx.input ctx.valid pc img.parent img.load args fit ctx.small
  rcases branch with ⟨no, mem, _, run, firstEq⟩ | ⟨yes, v, z, _, _, _, first, _, call, last, firstEq, callEq, lastEq, frame, out, number, result⟩
  · simp only [udpEvents, if_neg no]
    rw [← firstEq]
    exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, done⟩
  · simp only [udpEvents, if_pos yes]
    rw [← firstEq, ← callEq, ← lastEq]
    exact ⟨u, .trans (.parent first) (.trans (.load .udp call) (.parent last)), state, cursor,
      ⟨z.mem, z.regs.rax, frame, out, number, result⟩, done⟩

noncomputable def udp6Events (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (value : Record) :=
  let ptr := keyAddress s off value
  let first := (udp6CheckEvents base ptr wire value).map ScanEvent.scalar
  if canonicalPort wire value then
    first ++ (loadEvents base (localBase s) ptr layout .udp6 value.length ++
      (blockEvents base .at814 {r12 := outputBase s}).map ScanEvent.scalar)
  else first

theorem ScanState.do_udp6 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 786#64) :
    FieldRun base layout a s t off wire rows value
      (if canonicalPort wire value then .port 112 8 else .ignore)
      (udp6Events base layout s off wire value) := by
  obtain ⟨u, state, cursor, done, branch⟩ := r.udp6_branch ctx.mapping ctx.load ctx.table ctx.output
    ctx.input ctx.valid pc img.parent img.load args fit ctx.small
  rcases branch with ⟨no, mem, _, run, firstEq⟩ | ⟨yes, v, z, _, _, _, first, _, call, last, firstEq, callEq, lastEq, frame, out, number, result⟩
  · simp only [udp6Events, if_neg no]
    rw [← firstEq]
    exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, done⟩
  · simp only [udp6Events, if_pos yes]
    rw [← firstEq, ← callEq, ← lastEq]
    exact ⟨u, .trans (.parent first) (.trans (.load .udp6 call) (.parent last)), state, cursor,
      ⟨z.mem, z.regs.rax, frame, out, number, result⟩, done⟩

end Discv5.ENRDecode.X86_64
