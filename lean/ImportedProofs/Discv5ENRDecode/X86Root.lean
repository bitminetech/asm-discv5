import ImportedProofs.Discv5ENRDecode.X86Compare
import ImportedProofs.Discv5ENRDecode.X86Table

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

def localBase (s : Cpu) := s.regs.get .rsp - 104#64
def rootAddress (s : Cpu) := itemsPtr s + 24#64

def rootOps : List Instr :=
  [⟨.lea .q .rcx { base := some .rbp, disp := 0x1e0 }, 7⟩,
   ⟨.mov .q (.reg .r14) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
   ⟨.bin .add .q (.reg .r14) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := 0x10 }), 4⟩,
   ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩]

def rootReady (s t : Cpu) (rows : Array Record) : Cpu :=
  let count := BitVec.ofNat 64 rows.size
  {t with
    regs := ((t.regs.set .rcx (itemsPtr s)).set .r14 (rootAddress s)).set .rax count
    flags := Flags.add .q 24#64 (itemsPtr s) t.flags
    mem := t.mem.writeSize .q (localBase s) count
    rip := t.rip + 22#64}

structure TableRights (s : Cpu) (a : Authority) : Prop where
  read : ∀ j, j + 8 ≤ 9624 → DataPermitted a ⟨false, itemsPtr s + BitVec.ofNat 64 j, 8⟩
  write : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨true, localBase s + BitVec.ofNat 64 j, 8⟩
  load : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨false, localBase s + BitVec.ofNat 64 j, 8⟩
  apart : ∀ i < 9624, ∀ j < 56, itemsPtr s + BitVec.ofNat 64 i ≠ localBase s + BitVec.ofNat 64 j

variable {a : Authority} {s t : Cpu} {rows : Array Record}

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem run_root_setup (regs : ParseRegisters s t) (table : Table s t.mem rows)
    (access : TableRights s a) : Run a t rootOps (rootReady s t rows) := by
  let c := moveAddress t .rcx .rbp 480 7
  let d := loadWord c .r14 .rcx 8 4
  let e := addReg d .r14 .rcx 3
  let f := loadWord e .rax .rcx 16 4
  have address : c.regs.get .rcx = itemsPtr s := by
    change t.regs.get .rbp + 480#64 = _
    rw [regs.scratch, itemsPtr]
  have more : e.regs.get .rcx = itemsPtr s := address
  have stack : f.regs.get .rsp = localBase s := regs.stack
  have a1 := run_lea a t .rcx .rbp 480 7 regs.live
  have a2 := run_load a c .r14 .rcx 8 4 a1.live
    (by rw [address]; exact access.read 8 (by decide))
  have a3 := run_add a d .r14 .rcx 3 a2.live
  have a4 := run_load a e .rax .rcx 16 4 a3.live
    (by rw [more]; exact access.read 16 (by decide))
  have a5 := run_store a f .rsp 0 .rax 4 a4.live
    (by rw [stack]; exact access.write 0 (by decide))
  have effect : storeWord f .rsp 0 .rax 4 = rootReady s t rows := by
    have start : c.mem.readSize .q (c.regs.get .rcx + 8) = 24#64 := by
      rw [address]; exact table.start
    have size : e.mem.readSize .q (e.regs.get .rcx + 16) = BitVec.ofNat 64 rows.size := by
      rw [more]; exact table.count
    simp only [storeWord, stack]
    simp only [f, loadWord, size, Regs.get_set_same]
    simp (config := {decide := true}) only [e, addReg, d, loadWord, start, rootReady,
      Regs.get_set_same, Regs.get_set_ne, rootAddress, BitVec.add_assoc]
    simp [c, moveAddress, regs.scratch, itemsPtr, BitVec.add_assoc, BitVec.add_comm (24#64)]
  rw [← effect]
  exact ((((a1.append a2).append a3).append a4).append a5)

end Discv5.ENRDecode.X86_64
