import ImportedProofs.Secp256k1Verify.X86_64.RBoundPath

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

def storedR (u : Cpu) : Cpu := execute (storeScalar 0x220#64) u
def loadedS (u : Cpu) : Cpu := execute (readBE4 .r14 32 4) (storedR u)
def sPrefixTrace (u : Cpu) := parentTrace (storeScalar 0x220#64) u ++ parentTrace (readBE4 .r14 32 4) (storedR u)

structure LoadedS (s u v : Cpu) : Prop where
  pc : v.rip = s.rip + 0xc5#64
  live : v.ms = none
  preserved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → v.regs.get r = u.regs.get r
  memory : v.mem = writeLimbs u.mem (u.regs.get .rsp + 0x220#64) (words u)
  scalar : words v = digestWords (byteView v.mem) (s.regs.get .rdx + 32#64)

private theorem store_address (u : Cpu) (r : GPR) (off : Val) (width : Nat) :
    Crypto.Poly1305.X86_64.localAccesses u (storeWord r off width) =
      some [⟨true, u.regs.get .rsp + off, 8⟩] := by
  simp [storeWord, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

set_option linter.unusedSimpArgs false in
theorem store_access (u : Cpu) (base : Val) (live : u.ms = none) :
    dataEvents (storeScalar base) u = some
      ([0, 8, 16, 24].map fun off => ⟨true, u.regs.get .rsp + (base + off), 8⟩) := by
  simp (config := {failIfUnchanged := false}) only [storeScalar, dataEvents, store_address, Option.bind_some,
    Option.map_some, store_step, live, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem Entry.read_s_stage {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x89#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (sig : u.regs.get .r14 = s.regs.get .rdx) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (sPrefixTrace u) (loadedS u) ∧ LoadedS s u (loadedS u) := by
  let mid := storedR u
  have store : StoredScalar 0x220#64 u mid := store_scalar_effect u 0x220#64 live
  have live' : mid.ms = none := store.live.trans live
  have addr : mid.rip = s.rip + 0xa9#64 := by rw [store.pc, pc, BitVec.add_assoc]; rfl
  have slot (off : Val) : u.regs.get .rsp + (0x220#64 + off) =
      (stack s).base + (1464#64 + off) := by
    rw [sp]
    change (s.regs.get .rsp - 888#64) + (0x220#64 + off) =
      (s.regs.get .rsp - 1808#64) + (1464#64 + off)
    bv_omega
  have storeData : DataGrants a (storeScalar 0x220#64) u := by
    apply data_grants_of_events (store_access u 0x220#64 live)
    intro access member p byte
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, offAt, rfl⟩ := member
    rw [slot] at byte
    rcases offAt with eq | eq | eq | eq <;> subst off
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1464 8
        (by change 1464 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1472 8
        (by change 1472 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1480 8
        (by change 1480 + 8 ≤ 1808; decide) p (by simpa using byte)
    · exact checked_access true h.stackWrite.extent h.stackWrite.write 1488 8
        (by change 1488 + 8 ≤ 1808; decide) p (by simpa using byte)
  have pointer : mid.regs.get .r14 = s.regs.get .rdx := by rw [store.registers, sig]
  have data : DataGrants a (readBE4 .r14 32 4) mid := by
    apply load_be_grants live' .r14 32 4 (by decide) (by decide) (by decide)
    intro j hj p member
    rw [pointer] at member
    have limit : j + 8 ≤ 64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    exact checked_access false h.signatureRead.extent h.signatureRead.read j 8 limit p member
  have read : LoadedWords mid (loadedS u) .r14 32 4 := read_be live' _ _ _ (by decide) (by decide) (by decide)
  let code := h.executable .verify
  have run1 := path_replay store_scalar_sites.1 pc text ⟨code.code, code.separate⟩ storeData live'
  have run2 := path_replay read_s_code addr (run1.keeps_code code text)
    ⟨code.code, code.separate⟩ data (read.live.trans live')
  refine ⟨run1.append run2, ⟨?_, read.live.trans live', ?_, ?_, ?_⟩⟩
  · rw [read.rip, addr, BitVec.add_assoc]
    rfl
  · intro r a b c d
    rw [read.other r a b c d, store.registers]
  · exact read.mem.trans store.memory
  · rw [read.value, pointer, read.mem]

end Discv5.Imported.Secp256k1Verify.X86_64
