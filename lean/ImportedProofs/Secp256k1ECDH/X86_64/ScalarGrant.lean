import ImportedProofs.Secp256k1ECDH.X86_64.ScalarInputs

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64.Linked (LinkedReplay)

private theorem no_mem (a : Authority) (s : Cpu) (i : Instr)
    (h : Crypto.Poly1305.X86_64.localAccesses s i = some []) : DataGrants a [i] s :=
  ⟨⟨[], h, by simp⟩, trivial⟩

private theorem scalar_word_grant {a : Authority} {s : Cpu} (r : GPR) (off : Val) (len : Nat)
    (h : DataPermitted a ⟨false, s.regs.get .rbp + off, 8⟩) : DataGrants a (readWord r off len) s := by
  let access : DataAccess := ⟨false, s.regs.get .rbp + off, 8⟩
  have first : Crypto.Poly1305.X86_64.localAccesses s
      ⟨.mov .q (.reg r) (.mem (Crypto.ChaCha20.X86_64.fromReg .rbp off)), len⟩ = some [access] :=
    Crypto.Poly1305.X86_64.load_word_accesses s r .rbp off len
  refine ⟨⟨[access], first, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro b listed
  rw [List.mem_singleton.mp listed]
  exact h

private theorem compare_word_grant {a : Authority} {s : Cpu} (carry : Bool) (r : GPR) (off : Val)
    (live : s.ms = none) (h : DataPermitted a ⟨false, s.regs.get .rdx + off, 8⟩) :
    DataGrants a (compareWord carry r off) s := by
  let u := step ⟨.mov .q (.reg .rax) (.reg r), 3⟩ s
  have same : u.regs.get .rdx = s.regs.get .rdx := by
    unfold u
    rw [Crypto.P256.PointLoad.X86_64.copy_input _ _ live]
    simp [Crypto.P256.PointLoad.X86_64.copyInput, Regs.get_set_ne]
  let access : DataAccess := ⟨false, s.regs.get .rdx + off, 8⟩
  have first (kind : BinKind) (len : Nat) (arith : kind = .sub ∨ kind = .sbb) :
      Crypto.Poly1305.X86_64.localAccesses u
        ⟨.bin kind .q (.reg .rax) (.mem (Crypto.ChaCha20.X86_64.fromReg .rdx off)), len⟩ = some [access] := by
    rcases arith with rfl | rfl <;>
      simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg,
        Ea.addr, Ea.offset, same, access]
  have allowed : ∀ b ∈ [access], DataPermitted a b := by
    intro b listed
    rw [List.mem_singleton.mp listed]
    exact h
  cases carry
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[access], first .sub 3 (Or.inl rfl), allowed⟩, trivial⟩⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[access], first .sbb 4 (Or.inr rfl), allowed⟩, trivial⟩⟩

set_option maxHeartbeats 5000000 in
private theorem scalar_grants {s u : Cpu} {a : Authority} (entry : Entry s a)
    (opened : PeerReady s u) : DataGrants a readScalar u := by
  let a0 := u
  let a1 := loadedWord a0 .r11 0 4
  let a2 := loadedWord a1 .r10 8 4
  let a3 := loadedWord a2 .r9 16 4
  have a0Live : a0.ms = none := opened.live
  have input0 : a0.regs.get .rbp = s.regs.get .rsi := opened.scalar
  have input1 : a1.regs.get .rbp = s.regs.get .rsi := by simp [a1, loadedWord, Regs.get_set_ne, input0]
  have input2 : a2.regs.get .rbp = s.regs.get .rsi := by simp [a2, loadedWord, Regs.get_set_ne, input1]
  have input3 : a3.regs.get .rbp = s.regs.get .rsi := by simp [a3, loadedWord, Regs.get_set_ne, input2]
  have grant (u : Cpu) (same : u.regs.get .rbp = s.regs.get .rsi) (off : Nat) (fit : off + 8 ≤ 32) :
      DataPermitted a ⟨false, u.regs.get .rbp + BitVec.ofNat 64 off, 8⟩ := by
    rw [same]
    exact checked_access false entry.secretRead.extent entry.secretRead.read off 8 fit
  have step1 : execute (readWord .r11 0 4) a0 = a1 := read_word _ _ _ _ a0Live
  have step2 : execute (readWord .r10 8 4) a1 = a2 := read_word _ _ _ _ a0Live
  have step3 : execute (readWord .r9 16 4) a2 = a3 := read_word _ _ _ _ a0Live
  change DataGrants a readScalar a0
  simp only [readScalar, data_grants_append, Crypto.Poly1305.X86_64.execute_append, step1, step2, step3]
  exact ⟨⟨⟨scalar_word_grant .r11 0 4 (grant a0 input0 0 (by decide)),
    scalar_word_grant .r10 8 4 (grant a1 input1 8 (by decide))⟩,
    scalar_word_grant .r9 16 4 (grant a2 input2 16 (by decide))⟩,
    scalar_word_grant .r8 24 4 (grant a3 input3 24 (by decide))⟩

private theorem compare_grants {s : Cpu} {a : Authority} (entry : Entry s a)
    (u : Cpu) (live : u.ms = none) (pool : u.regs.get .rdx = s.rip + BitVec.ofNat 64 orderOffset) :
    DataGrants a compareModulus u := by
  let u1 := execute (compareWord false .r8 0) u
  let u2 := execute (compareWord true .r9 8) u1
  let u3 := execute (compareWord true .r10 16) u2
  have a0 := word_compare false .r8 0 u live
  have a1 := word_compare true .r9 8 u1 a0.live
  have a2 := word_compare true .r10 16 u2 a1.live
  have p1 : u1.regs.get .rdx = s.rip + BitVec.ofNat 64 orderOffset := (a0.saved .rdx (by decide)).trans pool
  have p2 : u2.regs.get .rdx = s.rip + BitVec.ofNat 64 orderOffset := (a1.saved .rdx (by decide)).trans p1
  have p3 : u3.regs.get .rdx = s.rip + BitVec.ofNat 64 orderOffset := (a2.saved .rdx (by decide)).trans p2
  have grant (v : Cpu) (hp : v.regs.get .rdx = s.rip + BitVec.ofNat 64 orderOffset) (off : Nat) (fit : off + 8 ≤ 32) :
      DataPermitted a ⟨false, v.regs.get .rdx + BitVec.ofNat 64 off, 8⟩ := by
    rw [hp]
    have grant := Discv5.Imported.Secp256k1PointAffine.X86_64.Readable.slice entry.image orderOffset 32
      (by change orderOffset + 32 ≤ 0x23b8; decide)
    exact checked_access false grant.extent grant.read off 8 fit
  simp only [compareModulus, data_grants_append, Crypto.Poly1305.X86_64.execute_append]
  exact ⟨⟨⟨compare_word_grant false .r8 0 live (grant u pool 0 (by decide)),
    compare_word_grant true .r9 8 a0.live (grant u1 p1 8 (by decide))⟩,
    compare_word_grant true .r10 16 a1.live (grant u2 p2 16 (by decide))⟩,
    compare_word_grant true .r11 24 a2.live (grant u3 p3 24 (by decide))⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem Entry.scalarMemory {s u : Cpu} {a : Authority} {events : List Crypto.X86_64.Event}
    (h : Entry s a) (r : PeerReady s u) (rights : ScopedAuthority (scope s) a)
    (path : LinkedReplay (familyAt s.rip) a s events u)
    (pc : u.rip = s.rip + 0x2f#64)
    (order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    ScalarMemory s.rip u a := by
  obtain ⟨table, _, live⟩ := order_location pc r.live
  have grants : DataGrants a scalarCode u := by
    simp only [scalarCode, data_grants_append, Crypto.Poly1305.X86_64.execute_append]
    exact ⟨⟨⟨scalar_grants h r, no_mem a _ orderAddress rfl⟩,
      compare_grants h (atCompare u) live table⟩, gate_has_no_data _ _⟩
  exact ⟨pc, r.live, path.keeps_code (h.executable .wrapper) (h.code .wrapper), h.executable .wrapper,
    grants, h.near 0x135 (by decide), r.order h rights pc order⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
