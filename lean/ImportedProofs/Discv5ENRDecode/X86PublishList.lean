import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86ListFields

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

def listFields (m : Mem) (ptr : Val) (value : Record) :=
  let len := BitVec.ofNat 64 value.length
  let header := BitVec.ofNat 64 (headerBytes len)
  valueFields m ptr (BitVec.ofNat 64 value.offset - header) (len + header)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {n : Nat} {value : Record}

def publishListEvents (base ptr : Val) (value : Record) :=
  listEvents base (BitVec.ofNat 64 value.length) ++ blockEvents base .at523 {r10 := ptr}

theorem ScanState.publish_list (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 497#64) (image : loaded (chunks layout) base t)
    (regs : ValueRegisters s t n value) (room : n < 128) :
    ∃ seen u, Limited 44 (family base layout) a t seen u ∧
      seen = publishListEvents base (pairPtr s n) value ∧ ScanState s u a off wire rows ∧
      u.rip = base + 886#64 ∧ u.regs.get .r15 = t.regs.get .r15 ∧
      FieldFrame s off wire t.mem u.mem ∧ u.mem = listFields t.mem (pairPtr s n) value := by
  obtain ⟨_, v, ⟨first, bound⟩, firstEq, ready, start⟩ := list_header r.regs.live pc image h.code
  have state := ready.frame.scan r
  obtain ⟨run, frame, mem, endPC⟩ := run_store_list h o state.regs.live start room
    (ready.slot.trans regs.slot)
  have second := run.replay (b := .at523) start
    (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code
  have after : ParseRegisters s (storeList v) := ⟨state.regs.live, state.regs.forward, state.regs.stack,
    state.regs.input, state.regs.scratch, state.regs.output⟩
  have secondEq : parentTrace Block.at523.ops v = blockEvents base .at523 {r10 := pairPtr s n} :=
    trace523 state.regs.live rfl start (ready.slot.trans regs.slot)
  refine ⟨_, _, ⟨first.append second, by count_steps⟩,
    by rw [firstEq, regs.width, secondEq]; rfl, frame.scan state after rfl rfl, endPC, ready.frame.index, ?_, ?_⟩
  · rw [← ready.frame.mem]; exact frame
  · rw [mem, ready.header, ready.frame.savedWidth, ready.width, regs.offset, regs.width, ready.frame.mem]
    rfl

end Discv5.ENRDecode.X86_64
