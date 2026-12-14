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

theorem ScanState.do_ipv4 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 622#64) :
    FieldRun base layout a s t off wire rows value (if value.length = 4 then .ipv4 else .ignore) := by
  have small := ctx.small
  obtain ⟨first, state, ready, dest⟩ := r.ipv4_size pc img.parent ctx.mapping.code args (by omega)
  split at dest
  next yes =>
    obtain ⟨last, final, _, done, mem⟩ := state.ip_finish ctx.mapping.toCountRights ctx.output dest
      (first.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent) ready (by omega)
    rw [if_pos yes]
    exact ⟨_, .parent ⟨first.append last, by count_steps⟩, final, rfl, mem, done⟩
  next no =>
    rw [if_neg no]
    exact ⟨_, .parent ⟨first, by count_steps⟩, state, rfl, rfl, dest⟩

theorem ScanState.do_ipv6 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 737#64) :
    FieldRun base layout a s t off wire rows value (if value.length = 16 then .ipv6 else .ignore) := by
  have small := ctx.small
  obtain ⟨first, state, ready, dest⟩ := r.ipv6_size pc img.parent ctx.mapping.code args (by omega)
  split at dest
  next yes =>
    obtain ⟨last, final, _, done, mem⟩ := state.ip6_finish ctx.mapping.toCountRights ctx.output dest
      (first.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent) ready (by omega)
    rw [if_pos yes]
    exact ⟨_, .parent ⟨first.append last, by count_steps⟩, final, rfl, mem, done⟩
  next no =>
    rw [if_neg no]
    exact ⟨_, .parent ⟨first, by count_steps⟩, state, rfl, rfl, dest⟩

theorem ScanState.do_udp (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 675#64) :
    FieldRun base layout a s t off wire rows value
      (if canonicalPort wire value then .port 88 2 else .ignore) := by
  obtain ⟨u, state, cursor, done, branch⟩ := r.udp_branch ctx.mapping ctx.load ctx.table ctx.output
    ctx.input ctx.valid pc img.parent img.load args fit ctx.small
  rcases branch with ⟨no, mem, _, run⟩ | ⟨yes, v, z, _, _, _, first, _, call, last, frame, out, number, result⟩
  · rw [if_neg no]; exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, done⟩
  · rw [if_pos yes]
    exact ⟨u, .trans (.parent first) (.trans (.load .udp call) (.parent last)), state, cursor,
      ⟨z.mem, z.regs.rax, frame, out, number, result⟩, done⟩

theorem ScanState.do_udp6 (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (args : Dispatch base s t off key value) (fit : value.offset + value.length ≤ wire.size)
    (pc : t.rip = base + 786#64) :
    FieldRun base layout a s t off wire rows value
      (if canonicalPort wire value then .port 112 8 else .ignore) := by
  obtain ⟨u, state, cursor, done, branch⟩ := r.udp6_branch ctx.mapping ctx.load ctx.table ctx.output
    ctx.input ctx.valid pc img.parent img.load args fit ctx.small
  rcases branch with ⟨no, mem, _, run⟩ | ⟨yes, v, z, _, _, _, first, _, call, last, frame, out, number, result⟩
  · rw [if_neg no]; exact ⟨u, .relax (.parent run) (by decide), state, cursor, mem, done⟩
  · rw [if_pos yes]
    exact ⟨u, .trans (.parent first) (.trans (.load .udp6 call) (.parent last)), state, cursor,
      ⟨z.mem, z.regs.rax, frame, out, number, result⟩, done⟩

end Discv5.ENRDecode.X86_64
