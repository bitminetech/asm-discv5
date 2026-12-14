import ImportedProofs.Discv5ENRDecode.X86CallEvents
import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86PortCall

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

variable {extent : Nat}

theorem ScanState.udp_branch (r : ScanState s t a off wire rows)
    (h : ParseMapping base layout a s extent off wire) (m : LoadMapping base layout a s)
    (g : TableRights s a) (o : OutputRights s a off wire) (w : WireRights s a base layout off wire)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    (pc : t.rip = base + 675#64) (image : loaded (chunks layout) base t)
    (callee : loaded loadImage (loadBase base) t) (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ u, ScanState s u a off wire rows ∧ u.regs.get .r15 = t.regs.get .r15 ∧ u.rip = base + 886#64 ∧
      ((¬canonicalPort wire value ∧ u.mem = t.mem ∧ ∃ seen, Limited 48 (family base layout) a t seen u ∧
          seen = udpCheckEvents base (keyAddress s off value) wire value) ∨
       (canonicalPort wire value ∧ ∃ v z first events last,
         Limited 48 (family base layout) a t first v ∧ v.mem = t.mem ∧
         Loaded base layout a .udp v z value.length events ∧
         Limited 12 (family base layout) a z last u ∧
         first = udpCheckEvents base (keyAddress s off value) wire value ∧
         seenLoad base layout .udp v events =
           loadEvents base (localBase s) (keyAddress s off value) layout .udp value.length ∧
         last = blockEvents base .at711 {r12 := outputBase s} ∧
         KeepsFrame s t.mem z.mem ∧ Unchanged t.mem z.mem (outputBase s) 3208 ∧
         z.regs.rax.toNat = Discv5.LoadBE.reference (rowBytes wire value) ∧
         u.mem = flagWrite s (outputWrite s z.mem 88 z.regs.rax) 2)) := by
  obtain ⟨_, v, ⟨first, firstBound⟩, traceEq, state, cursor, mem, branch⟩ := r.udp_check pc image h.code args fit small
  rcases branch with ⟨yes, here, ptr, len⟩ | ⟨no, done⟩
  · have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
    have next := first.keeps_code keep image
    have load := first.keeps_code (m.authority h.toClearRights) callee
    obtain ⟨z, events, call, number⟩ := IsLoad.udp.invoke h m state.regs here next load g
      (row := value) (Nat.le_trans yes.1 (by decide)) ptr len state.bytes w valid fit
    obtain ⟨ready, preserved, output, frame⟩ := call.port_frame state h w
    obtain ⟨last, result, _, done, written⟩ := ready.udp_finish h.toCountRights o call.pc
      (call.keeps_code keep next)
    have callEq := call.events state.regs here ptr
    have lastEq : parentTrace Block.at711.ops z = blockEvents base .at711 {r12 := outputBase s} :=
      trace711 ready.regs.live rfl call.pc ready.regs.output
    rw [mem] at frame output
    exact ⟨_, result, (show z.regs.get .r15 = t.regs.get .r15 from preserved.trans cursor), done,
      .inr ⟨yes, v, z, _, events, _, ⟨first, firstBound⟩, mem, call, ⟨last, by count_steps⟩,
        traceEq, callEq, lastEq, frame, output, number, written⟩⟩
  · exact ⟨v, state, cursor, done, .inl ⟨no, mem, _, ⟨first, firstBound⟩, traceEq⟩⟩

theorem ScanState.udp6_branch (r : ScanState s t a off wire rows)
    (h : ParseMapping base layout a s extent off wire) (m : LoadMapping base layout a s)
    (g : TableRights s a) (o : OutputRights s a off wire) (w : WireRights s a base layout off wire)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    (pc : t.rip = base + 786#64) (image : loaded (chunks layout) base t)
    (callee : loaded loadImage (loadBase base) t) (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ u, ScanState s u a off wire rows ∧ u.regs.get .r15 = t.regs.get .r15 ∧ u.rip = base + 886#64 ∧
      ((¬canonicalPort wire value ∧ u.mem = t.mem ∧ ∃ seen, Limited 48 (family base layout) a t seen u ∧
          seen = udp6CheckEvents base (keyAddress s off value) wire value) ∨
       (canonicalPort wire value ∧ ∃ v z first events last,
         Limited 48 (family base layout) a t first v ∧ v.mem = t.mem ∧
         Loaded base layout a .udp6 v z value.length events ∧
         Limited 12 (family base layout) a z last u ∧
         first = udp6CheckEvents base (keyAddress s off value) wire value ∧
         seenLoad base layout .udp6 v events =
           loadEvents base (localBase s) (keyAddress s off value) layout .udp6 value.length ∧
         last = blockEvents base .at814 {r12 := outputBase s} ∧
         KeepsFrame s t.mem z.mem ∧ Unchanged t.mem z.mem (outputBase s) 3208 ∧
         z.regs.rax.toNat = Discv5.LoadBE.reference (rowBytes wire value) ∧
         u.mem = flagWrite s (outputWrite s z.mem 112 z.regs.rax) 8)) := by
  obtain ⟨_, v, ⟨first, firstBound⟩, traceEq, state, cursor, mem, branch⟩ := r.udp6_check pc image h.code args fit small
  rcases branch with ⟨yes, here, ptr, len⟩ | ⟨no, done⟩
  · have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
    have next := first.keeps_code keep image
    have load := first.keeps_code (m.authority h.toClearRights) callee
    obtain ⟨z, events, call, number⟩ := IsLoad.udp6.invoke h m state.regs here next load g
      (row := value) (Nat.le_trans yes.1 (by decide)) ptr len state.bytes w valid fit
    obtain ⟨ready, preserved, output, frame⟩ := call.port_frame state h w
    obtain ⟨last, result, _, done, written⟩ := ready.udp6_finish h.toCountRights o call.pc
      (call.keeps_code keep next)
    have callEq := call.events state.regs here ptr
    have lastEq : parentTrace Block.at814.ops z = blockEvents base .at814 {r12 := outputBase s} :=
      trace814 ready.regs.live rfl call.pc ready.regs.output
    rw [mem] at frame output
    exact ⟨_, result, (show z.regs.get .r15 = t.regs.get .r15 from preserved.trans cursor), done,
      .inr ⟨yes, v, z, _, events, _, ⟨first, firstBound⟩, mem, call, ⟨last, by count_steps⟩,
        traceEq, callEq, lastEq, frame, output, number, written⟩⟩
  · exact ⟨v, state, cursor, done, .inl ⟨no, mem, _, ⟨first, firstBound⟩, traceEq⟩⟩

end Discv5.ENRDecode.X86_64
