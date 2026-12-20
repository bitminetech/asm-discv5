import ImportedProofs.Secp256k1Sign.RecordChangeHeader
import ImportedProofs.Secp256k1Sign.RecordChangeEvent
import ImportedProofs.Secp256k1Sign.RecordChangeIncomingRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRouteRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Discv5.EntrySet.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort LeanRV64D
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM (mappedBytes)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000


variable {s q : CPU} {base : Addr} {e : EntrySet.Entry} {req : Request}
    {layout : TranslatedMemory} {m : RegisterMachine} {p : Placement}

private theorem mapped_word (p : Placement) (m : RegisterMachine) (a : Addr) (j : Nat) (hj : j < 8) :
    (view p m).byteAt (a + BitVec.ofNat 64 j) = Action.littleByte (mappedBytes (view p m) a 8) j := by
  simp only [mappedBytes,BitVec.add_assoc,BitVec.reduceAdd]
  generalize b1 : (view p m).byteAt (a + 1#64) = v1
  generalize b2 : (view p m).byteAt (a + 2#64) = v2
  generalize b3 : (view p m).byteAt (a + 3#64) = v3
  generalize b4 : (view p m).byteAt (a + 4#64) = v4
  generalize b5 : (view p m).byteAt (a + 5#64) = v5
  generalize b6 : (view p m).byteAt (a + 6#64) = v6
  generalize b7 : (view p m).byteAt (a + 7#64) = v7
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Action.littleByte] <;> bv_decide

private theorem frame_at {n : Nat}
    (mapping : VirtualState layout m q) (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < n, layout.observed (s.reg 9 + BitVec.ofNat 64 i)) (mem : q.mem = s.mem) :
    EventFrame s.mem.read8 (view p m).byteAt (s.reg 9) n := by
  intro i hi
  let a := s.reg 9 + BitVec.ofNat 64 i
  change (m.mem[(p.physical a).toNat]?).getD 0 = _
  rw [physical]
  exact (mapping.ram a (visible i hi)).trans (congrArg (fun b : Arm64.Memory => b.read8 a) mem)

theorem entry_event (pc : s.pc = base + 60) (tag : kind s = 5#64)
    (mapping : VirtualState layout m (toEntry base s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48 + e.value.length, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (valid : e.Valid) (fields : EntryFields s.mem.read8 (s.reg 9)
      (s.mem.read64 (s.reg 9+16)) (s.mem.read64 (s.reg 9+40)) e) :
    input p m = e ∧ (keyLoan m).size = e.key.length ∧ (valueLoan m).size = e.value.length := by
  obtain ⟨_,_,_,ptr,n,data,k,_,mem⟩ := enter_entry s base pc (by rw [tag];decide)
  have kept := fields.move valid (frame_at mapping physical visible mem)
  have eleven := mapping.regs.gprs 11
  have twelve := mapping.regs.gprs 12
  have thirteen := mapping.regs.gprs 13
  have fourteen := mapping.regs.gprs 14
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,ptr] at eleven
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq,n] at twelve
  rw [show readGpr m 13 = (m.regs.get? .x13).map id from rfl,Option.map_id,id_eq,data] at thirteen
  rw [show readGpr m 14 = (m.regs.get? .x14).map id from rfl,Option.map_id,id_eq,k] at fourteen
  simp only [input,keyLoan,valueLoan,eleven,twelve,thirteen,fourteen,Option.getD_some]
  exact ⟨kept.item,fields.keyLength,fields.valueLength⟩

open Discv5.SetEndpoint.RISCV64 (ipBytes requestedEntries family port endpointAddress)

theorem endpoint_event (pc : s.pc = base + 60) (tag : kind s = 4#64)
    (mapping : VirtualState layout m (toEndpoint base s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (fields : EndpointFields s.mem.read8 (s.reg 9+16)
      (s.mem.read64 (s.reg 9+16+8#64)) (s.mem.read64 (s.reg 9+16)) req) :
    requestedEntries p m = req.writes ∧
      (family p m,port p m) = req.header := by
  obtain ⟨_,_,_,ptr,_,mem⟩ := enter_endpoint s base pc tag
  have same := frame_at mapping physical visible mem
  have kept := fields.move same
  have eleven := mapping.regs.gprs 11
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,ptr] at eleven
  have addr : endpointAddress m = s.reg 9 + 16 := by rw [endpointAddress,eleven];rfl
  have portEq : port p m = s.mem.read64 (s.reg 9 + 16) := by
    rw [port,addr]
    exact same.word_at 16 (by decide) (mapped_word p m _)
  have familyEq : family p m = s.mem.read64 (s.reg 9 + 16 + 8#64) := by
    rw [family,addr,BitVec.add_assoc]
    exact same.word_at 24 (by decide) (mapped_word p m (s.reg 9 + 24))
  have ip (n : Nat) : ipBytes p m n = ipField (view p m).byteAt (s.reg 9+16) n := by
    simp only [ipBytes,ipField,addr]
  rw [requestedEntries,portEq,familyEq,ip,ip]
  exact ⟨kept.writes,fields.header⟩

end Discv5.RecordChange.RISCV64
