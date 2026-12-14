import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86KeyCopy

import ImportedProofs.Discv5ENRDecode.X86CallEvents
import ImportedProofs.Discv5ENRDecode.X86TraceFlags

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

variable {extent : Nat} {key value : Record}

theorem ScanState.secp_branch (r : ScanState s t a off wire rows)
    (h : ParseMapping base layout a s extent off wire) (m : CopyMapping base layout a s)
    (g : TableRights s a) (o : OutputRights s a off wire) (w : WireRights s a base layout off wire)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    (pc : t.rip = base + 852#64) (image : loaded (chunks layout) base t)
    (callee : loaded copyImage (copyBase base) t) (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ u, ScanState s u a off wire rows ∧ u.regs.get .r15 = t.regs.get .r15 ∧
      ((value.length ≠ 33 ∧ u.rip = base + 1158#64 ∧ u.mem = t.mem ∧
          ∃ seen, Limited 48 (family base layout) a t seen u ∧ seen = blockEvents base .at852 {}) ∨
       (value.length = 33 ∧ u.rip = base + 886#64 ∧
         ∃ v z first events last, Limited 48 (family base layout) a t first v ∧ v.mem = t.mem ∧ ParseRegisters s v ∧
         Copied base layout a .key v z (keyAddress s off value) (compressedPtr s) 33 events ∧
         Limited 12 (family base layout) a z last u ∧
         first = blockEvents base .at852 {} ++ blockEvents base .at862 {} ∧
         seenCopy layout .key v events =
           copyEvents base (localBase s) (keyAddress s off value) (compressedPtr s) layout .key 33 ∧
         last = blockEvents base .at880 {rsp := localBase s} ∧ FieldFrame s off wire t.mem z.mem ∧
         readBytes z.mem (compressedPtr s) 33 = (rowBytes wire value).map UInt8.toBitVec ∧
         u.mem = localWrite s z.mem 24 (localRead s z.mem 24 ||| 2))) := by
  obtain ⟨first, state, next, branch⟩ := r.secp_size pc image h.code args (by omega)
  have firstEq : parentTrace Block.at852.ops t = blockEvents base .at852 {} := trace852 r.regs.live rfl pc
  split at branch
  next len =>
    have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
    obtain ⟨setup, ready, here, dst, src, count⟩ := state.key_setup branch
      (first.keeps_code keep image) h.code next
    have both := first.append setup
    have current := both.keeps_code keep image
    have copy := both.keeps_code (m.authority h.toClearRights) callee
    have area := r.key_slice h.toClearRights m o valid fit len
    obtain ⟨z, events, call⟩ := IsCopy.key.invoke h.toClearRights m ready.regs here current copy dst src count area
    obtain ⟨saved, cursor, frame⟩ := call.key_frame ready h o w
    have bytes := (ready.bytes.push h w ready.regs .key).copy_bytes fit
    rw [len] at bytes
    obtain ⟨flag, result, mem, _, _⟩ := saved.mark h.toCountRights g w o 2
    have last := Run.replay (b := .at880) flag call.pc (call.keeps_code keep current) h.code
    have done : (markField z 2).rip = base + 886#64 := by
      change z.rip + 6#64 = _
      rw [call.pc, BitVec.add_assoc]; rfl
    have setupEq : parentTrace Block.at862.ops (secpSize t) = blockEvents base .at862 {} :=
      trace862 state.regs.live rfl branch
    have callEq := call.events ready.regs here dst src count
    have lastEq : parentTrace Block.at880.ops z = blockEvents base .at880 {rsp := localBase s} :=
      trace880 saved.regs.live rfl call.pc saved.regs.stack
    exact ⟨_, result, cursor, .inr ⟨len, done, _, z, _, events, _, ⟨both, by count_steps⟩, rfl, ready.regs, call, ⟨last, by count_steps⟩,
      by rw [firstEq, setupEq], callEq, lastEq, frame,
      call.bytes.trans bytes, mem⟩⟩
  next bad => exact ⟨_, state, rfl, .inl ⟨bad, branch, rfl, _, ⟨first, by count_steps⟩, firstEq⟩⟩

end Discv5.ENRDecode.X86_64
