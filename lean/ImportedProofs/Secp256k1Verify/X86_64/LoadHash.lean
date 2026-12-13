import ImportedProofs.Secp256k1Verify.X86_64.LoadS

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted dataEvents data_grants_of_events)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModMul.X86_64 (writeLimbs)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def storedS (u : Cpu) : Cpu := execute (storeScalar 0x240#64) u
def loadedHash (u : Cpu) : Cpu := execute (readBE4 .r13 0 4) (storedS u)
def hashPrefixTrace (u : Cpu) := parentTrace (storeScalar 0x240#64) u ++ parentTrace (readBE4 .r13 0 4) (storedS u)

structure LoadedHash (s u v : Cpu) : Prop where
  pc : v.rip = s.rip + 0x13b#64
  live : v.ms = none
  preserved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → v.regs.get r = u.regs.get r
  memory : v.mem = writeLimbs u.mem (u.regs.get .rsp + 0x240#64) (words u)
  scalar : words v = digestWords (byteView v.mem) (s.regs.get .rsi)

theorem Entry.read_hash_stage {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0xff#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (hashPtr : u.regs.get .r13 = s.regs.get .rsi) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (hashPrefixTrace u) (loadedHash u) ∧ LoadedHash s u (loadedHash u) := by
  let mid := storedS u
  have store : StoredScalar 0x240#64 u mid := store_scalar_effect u 0x240#64 live
  have live' : mid.ms = none := store.live.trans live
  have addr : mid.rip = s.rip + 0x11f#64 := by rw [store.pc, pc, BitVec.add_assoc]; rfl
  have slot (off : Val) : u.regs.get .rsp + (0x240#64 + off) =
      (stack s).base + (1496#64 + off) := by
    rw [sp]
    change (s.regs.get .rsp - 888#64) + (0x240#64 + off) =
      (s.regs.get .rsp - 1808#64) + (1496#64 + off)
    bv_omega
  have storeData : DataGrants a (storeScalar 0x240#64) u := by
    apply data_grants_of_events (store_access u 0x240#64 live)
    intro access member p byte
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, offAt, rfl⟩ := member
    rw [slot] at byte
    rcases offAt with eq | eq | eq | eq <;> subst off
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1496 8
        (by change 1496 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1504 8
        (by change 1504 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1512 8
        (by change 1512 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1520 8
        (by change 1520 + 8 ≤ 1808; decide) p (by simpa using byte)
  have pointer : mid.regs.get .r13 = s.regs.get .rsi := by rw [store.registers, hashPtr]
  have data : DataGrants a (readBE4 .r13 0 4) mid := by
    apply load_be_grants live' .r13 0 4 (by decide) (by decide) (by decide)
    intro j hj p member
    rw [pointer] at member
    have limit : j + 8 ≤ 32 := by
      simp only [Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    exact checked_access false h.hashRead.extent h.hashRead.read j 8 limit p member
  have read : LoadedWords mid (loadedHash u) .r13 0 4 := read_be live' _ _ _ (by decide) (by decide) (by decide)
  let code := h.executable .verify
  have run1 := path_replay store_scalar_sites.2.1 pc text ⟨code.code, code.separate⟩ storeData live'
  have run2 := path_replay read_hash_code addr (run1.keeps_code code text)
    ⟨code.code, code.separate⟩ data (read.live.trans live')
  refine ⟨run1.append run2, ⟨?_, read.live.trans live', ?_, ?_, ?_⟩⟩
  · rw [read.rip, addr, BitVec.add_assoc]
    rfl
  · intro r a b c d
    rw [read.other r a b c d, store.registers]
  · exact read.mem.trans store.memory
  · rw [read.value, pointer, read.mem, BitVec.add_zero]

end Discv5.Imported.Secp256k1Verify.X86_64
