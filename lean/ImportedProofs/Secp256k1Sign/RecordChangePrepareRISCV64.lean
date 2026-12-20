import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

variable {s q : CPU} {base : Addr} {e : EntrySet.Entry} {req : Request}
    {layout : TranslatedMemory} {m : RegisterMachine} {p : Placement}
    {initial : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem saved_registers (h : VirtualState layout m q) : ∀ i < 13, ∃ value, savedGpr m i = some value := by
  intro i hi
  match i with
  | 0 => exact ⟨q.reg 1,reg_eq (h.regs.gprs 1)⟩
  | 1 => exact ⟨q.reg 8,reg_eq (h.regs.gprs 8)⟩
  | 2 => exact ⟨q.reg 9,reg_eq (h.regs.gprs 9)⟩
  | 3 => exact ⟨q.reg 18,reg_eq (h.regs.gprs 18)⟩
  | 4 => exact ⟨q.reg 19,reg_eq (h.regs.gprs 19)⟩
  | 5 => exact ⟨q.reg 20,reg_eq (h.regs.gprs 20)⟩
  | 6 => exact ⟨q.reg 21,reg_eq (h.regs.gprs 21)⟩
  | 7 => exact ⟨q.reg 22,reg_eq (h.regs.gprs 22)⟩
  | 8 => exact ⟨q.reg 23,reg_eq (h.regs.gprs 23)⟩
  | 9 => exact ⟨q.reg 24,reg_eq (h.regs.gprs 24)⟩
  | 10 => exact ⟨q.reg 25,reg_eq (h.regs.gprs 25)⟩
  | 11 => exact ⟨q.reg 26,reg_eq (h.regs.gprs 26)⟩
  | 12 => exact ⟨q.reg 27,reg_eq (h.regs.gprs 27)⟩
  | _ + 13 => omega

private theorem incoming_at (mapping : VirtualState layout m q)
    (physical : ∀ a, p.physical a = layout.backing a)
    (root : m.regs.get? .x10 = some (s.reg 18)) (mem : q.mem = s.mem)
    (data : StateInput initial (s.reg 18) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (observed : ∀ i < 2096, layout.observed (s.reg 18 + BitVec.ofNat 64 i))
    (stable : Same (window s.mem.read8 (s.reg 18)) (stateAt initial (s.reg 18))) :
    Incoming initial x sk p m := by
  have ptr : stateAddress m = s.reg 18 := by rw [stateAddress,root];rfl
  constructor
  · rw [ptr];exact data
  · exact order
  · rw [ptr]
    intro i hi
    apply Eq.trans _ (stable i hi)
    let a := s.reg 18 + BitVec.ofNat 64 i
    change (m.mem[(p.physical a).toNat]?).getD 0 = _
    rw [physical]
    exact (mapping.ram a (observed i hi)).trans (congrArg (fun b : Arm64.Memory => b.read8 a) mem)

theorem prepare_entry (pc : s.pc = base + 60) (tag : kind s = 5#64)
    (mapping : VirtualState layout m (toEntry base s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48 + e.value.length, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (valid : e.Valid) (fields : EntryFields s.mem.read8 (s.reg 9)
      (s.mem.read64 (s.reg 9+16)) (s.mem.read64 (s.reg 9+40)) e)
    (data : StateInput initial (s.reg 18) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (observed : ∀ i < 2096, layout.observed (s.reg 18 + BitVec.ofNat 64 i))
    (stable : Same (window s.mem.read8 (s.reg 18)) (stateAt initial (s.reg 18)))
    (grant : EntryAccess.Grant p m
      ⟨base + relative .entry,s.reg 2,s.reg 18,base + 100,
        s.reg 9 + 24,e.key.length,s.reg 9 + 48,e.value.length⟩)
    (platform : Boundary p m (base + relative .entry)) :
    Incoming initial x sk p m ∧ Entry p m (base + relative .entry) ∧
      input p m = e := by
  obtain ⟨payload,kn,vn⟩ := entry_event pc tag mapping physical visible valid fields
  obtain ⟨ip,back,root,ptr,keySize,valuePtr,valueSize,sp,mem⟩ := enter_entry s base pc (by rw [tag];decide)
  have r1 : m.regs.get? .x1 = some ((toEntry base s).reg 1) := reg_eq (mapping.regs.gprs 1)
  rw [back] at r1
  have r2 : m.regs.get? .x2 = some ((toEntry base s).reg 2) := reg_eq (mapping.regs.gprs 2)
  rw [sp] at r2
  have r10 : m.regs.get? .x10 = some ((toEntry base s).reg 10) := reg_eq (mapping.regs.gprs 10)
  rw [root] at r10
  have r11 : m.regs.get? .x11 = some ((toEntry base s).reg 11) := reg_eq (mapping.regs.gprs 11)
  rw [ptr] at r11
  have r12 : m.regs.get? .x12 = some ((toEntry base s).reg 12) := reg_eq (mapping.regs.gprs 12)
  rw [keySize] at r12
  have r13 : m.regs.get? .x13 = some ((toEntry base s).reg 13) := reg_eq (mapping.regs.gprs 13)
  rw [valuePtr] at r13
  have r14 : m.regs.get? .x14 = some ((toEntry base s).reg 14) := reg_eq (mapping.regs.gprs 14)
  rw [valueSize] at r14
  have incoming := incoming_at mapping physical r10 mem data order observed stable
  have shape : EntryAccess.layout m (base + relative .entry) =
      ⟨base + relative .entry,s.reg 2,s.reg 18,base + 100,
        s.reg 9 + 24,e.key.length,s.reg 9 + 48,e.value.length⟩ := by
    rw [EntryAccess.layout,kn,vn]
    simp only [keyLoan,valueLoan,r13,stackPointer,stateAddress,link,r1,r2,r10,r11,Option.getD_some]
  rw [← shape] at grant
  refine ⟨incoming,EntryAccess.establish grant incoming (by rw [payload];exact valid)
    (mapping.regs.pc.trans (congrArg some ip)) ?_ ?_ ?_ ?_ ?_ ?_ (saved_registers mapping) ?_ platform,payload⟩
  all_goals simp [keyLoan,valueLoan,r12,r13,r14,stackPointer,stateAddress,link,r1,r2,r10,r11]

theorem prepare_endpoint (pc : s.pc = base + 60) (tag : kind s = 4#64)
    (mapping : VirtualState layout m (toEndpoint base s))
    (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 48, layout.observed (s.reg 9 + BitVec.ofNat 64 i))
    (fields : EndpointFields s.mem.read8 (s.reg 9+16)
      (s.mem.read64 (s.reg 9+16+8#64)) (s.mem.read64 (s.reg 9+16)) req)
    (data : StateInput initial (s.reg 18) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (observed : ∀ i < 2096, layout.observed (s.reg 18 + BitVec.ofNat 64 i))
    (stable : Same (window s.mem.read8 (s.reg 18)) (stateAt initial (s.reg 18)))
    (grant : EndpointAccess.Grant p m
      ⟨base + relative .endpoint,s.reg 2,s.reg 18,base + 80,
        s.reg 9 + 16⟩)
    (platform : SetEndpoint.RISCV64.Boundary p m (base + relative .endpoint)) :
    Incoming initial x sk p m ∧ SetEndpoint.RISCV64.Entry p m (base + relative .endpoint) ∧
      SetEndpoint.RISCV64.requestedEntries p m = req.writes := by
  obtain ⟨payload,_⟩ := endpoint_event pc tag mapping physical visible fields
  obtain ⟨ip,back,root,ptr,sp,mem⟩ := enter_endpoint s base pc tag
  have r1 : m.regs.get? .x1 = some ((toEndpoint base s).reg 1) := reg_eq (mapping.regs.gprs 1)
  rw [back] at r1
  have r2 : m.regs.get? .x2 = some ((toEndpoint base s).reg 2) := reg_eq (mapping.regs.gprs 2)
  rw [sp] at r2
  have r10 : m.regs.get? .x10 = some ((toEndpoint base s).reg 10) := reg_eq (mapping.regs.gprs 10)
  rw [root] at r10
  have r11 : m.regs.get? .x11 = some ((toEndpoint base s).reg 11) := reg_eq (mapping.regs.gprs 11)
  rw [ptr] at r11
  have incoming := incoming_at mapping physical r10 mem data order observed stable
  have shape : EndpointAccess.layout m (base + relative .endpoint) =
      ⟨base + relative .endpoint,s.reg 2,s.reg 18,base + 80,
        s.reg 9 + 16⟩ := by
    simp only [EndpointAccess.layout,SetEndpoint.RISCV64.stackPointer,SetEndpoint.RISCV64.stateAddress,
      SetEndpoint.RISCV64.endpointAddress,stackPointer,stateAddress,link,r1,r2,r10,r11,Option.getD_some]
  rw [← shape] at grant
  refine ⟨incoming,EndpointAccess.establish grant incoming
    (mapping.regs.pc.trans (congrArg some ip)) ?_ ?_ ?_ (saved_registers mapping) ?_ platform,payload⟩
  all_goals simp [SetEndpoint.RISCV64.stackPointer,SetEndpoint.RISCV64.stateAddress,
    SetEndpoint.RISCV64.endpointAddress,stackPointer,stateAddress,link,r1,r2,r10,r11]

end Discv5.RecordChange.RISCV64
