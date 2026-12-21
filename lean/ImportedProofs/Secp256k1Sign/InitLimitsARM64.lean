import ImportedProofs.Secp256k1Sign.InitSelectARM64


namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (run_cons address_effect move_effect)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 32000
set_option maxHeartbeats 700000

private theorem load (s : State) (off v : Address)
    (h : s.mem.read64 (s.readReg64 .x19 + off) = v)
    (r : s.mem.canRead (s.readReg64 .x19 + off) 8 = true) :
    runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 off)] s =
      (s.writeReg64 .x9 v).advancePC := by
  rw [← h]; exact read_word s 9 19 off (by decide) r

private theorem pair (s : State) (r : BitVec 5) (off u v : Address)
    (f : s.mem.read64 (s.readReg64 .x19 + off) = u)
    (g : s.mem.read64 (s.readReg64 .x19 + (off + 8#64)) = v)
    (a : s.mem.canRead (s.readReg64 .x19 + off) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x19 + (off + 8#64)) 8 = true) :
    runDecoded [.ldp .W64 false .x9 (.gpr r) (.Offset .x19 off)] s =
      ((s.writeReg64 .x9 u).writeReg64 (.gpr r) v).advancePC := by
  rw [← f,← g]; exact pair_load s r off a b

private theorem two (a b : Instr) (tail : List Instr) (s : State) :
    runDecoded (a :: b :: tail) s = runDecoded tail (runDecoded [a,b] s) :=
  run_append [a,b] tail s

structure Access (m : Memory) (q p : Address) : Prop where
  read : ∀ i : Nat, i + 8 ≤ 152 → m.canRead (q + BitVec.ofNat 64 i) 8 = true
  write : ∀ i : Nat, i + 8 ≤ 2096 → m.canWrite (p + BitVec.ofNat 64 i) 8 = true

theorem Access.store {m : Memory} {q p : Address} (h : Access m q p) (x v : Address) :
    Access (m.write64 x v) q p where
  read i hi := canRead_write64 _ _ _ _ _ (h.read i hi)
  write i hi := (canWrite_write64 _ _ _ _ _).trans (h.write i hi)

structure Limited (s t : State) (c : Config) : Prop where
  pc : t.pc = s.pc + 80
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = limitStores s.mem (s.readReg64 .x20) c
  dst : t.readReg64 .x0 = s.readReg64 .x20
  entropy : t.readReg64 .x1 = s.readReg64 .x19 + 40
  kept : ∀ r : BitVec 5, 19 ≤ r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def setup : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 32),
   .str .X64 .x9 (.Offset .x20 104),
   .ldp .W64 false .x9 .x10 (.Offset .x19 112),
   .str .X64 .x9 (.Offset .x20 2056),
   .str .X64 .x10 (.Offset .x20 2064)]

theorem setup_effect (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    let t := runDecoded setup s
    t.pc = s.pc + 20 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.mem = throughTable s.mem (s.readReg64 .x20) c ∧
    ∀ r : BitVec 5, 19 ≤ r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let p := s.readReg64 .x20
  have a := rights.store (p+104) c.seq.toBitVec
  rw [setup,run_cons,load _ 32 _ h.config.loaded.seq (rights.read 32 (by decide)),
    run_cons,store_word _ .x9 104 (by exact rights.write 104 (by decide)),
    run_cons,pair _ 10#5 112 c.bucketLimit.toBitVec c.tableLimit.toBitVec (by exact h.afterSeq.config.loaded.bucketLimit)
      (by exact h.afterSeq.config.loaded.tableLimit) (by exact a.read 112 (by decide))
      (by exact a.read 120 (by decide)),
    run_cons,store_word _ .x9 2056 (by
      simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2056 (by decide)),
    store_word _ .x10 2064 (by
      simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2064 (by decide))]
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,throughTable,throughSeq,throughBucket]
  · intro r hr
    have h9 : r ≠ 9#5 := by bv_omega
    have h10 : r ≠ 10#5 := by bv_omega
    simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,h9,h10]

def addSubnets (m : Memory) (p : Address) (c : Config) :=
  (m.write64 (p+2072) (clamp c.subnet4.toBitVec 32)).write64 (p+2080) (clamp c.subnet6.toBitVec 128)

def subnets : List Instr :=
  [.ldp .W64 false .x9 .x11 (.Offset .x19 128),
   .moveWide .W64 .MOVZ .x10 32 0,
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x9 .x9 .x10 .LS,
   .str .X64 .x9 (.Offset .x20 2072),
   .moveWide .W64 .MOVZ .x10 128 0,
   .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x11 .x11 .x10 .LS,
   .str .X64 .x11 (.Offset .x20 2080)]

theorem subnets_effect (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    let t := runDecoded subnets s
    t.pc = s.pc + 36 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.mem = addSubnets s.mem (s.readReg64 .x20) c ∧
    ∀ r : BitVec 5, 19 ≤ r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have m4 (t : State) : runDecoded [.moveWide .W64 .MOVZ .x10 32 0] t =
      (t.writeReg64 .x10 32).advancePC := rfl
  have m6 (t : State) : runDecoded [.moveWide .W64 .MOVZ .x10 128 0] t =
      (t.writeReg64 .x10 128).advancePC := rfl
  rw [subnets,run_cons,pair _ 11#5 128 c.subnet4.toBitVec c.subnet6.toBitVec (by exact h.config.loaded.subnet4)
      (by exact h.config.loaded.subnet6) (by exact rights.read 128 (by decide))
      (by exact rights.read 136 (by decide)),
    run_cons,m4,two,compare_select _ 9#5,
    run_cons,store_word _ .x9 2072 (by exact rights.write 2072 (by decide)),
    run_cons,m6,two,compare_select _ 11#5,
    store_word _ .x11 2080 (by
      simp [State.advancePC,State.setPState,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,canWrite_write64]
      exact rights.write 2080 (by decide))]
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [State.advancePC,State.setPState,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,addSubnets]
  · intro r hr
    have h9 : r ≠ 9#5 := by bv_omega
    have h10 : r ≠ 10#5 := by bv_omega
    have h11 : r ≠ 11#5 := by bv_omega
    simp [State.setPState,State.advancePC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,h9,h10,h11]

def lan : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 144),
   .addSubImm .W64 .SUBS .xzr .x9 0 false,
   .condSelect .W64 .CSINC .x9 .xzr .xzr .EQ,
   .str .X64 .x9 (.Offset .x20 2088),
   mov .x0 .x20,
   address .x1 .x19 40]

theorem lan_effect (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    let t := runDecoded lan s
    t.pc = s.pc + 24 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.mem = s.mem.write64 (s.readReg64 .x20 + 2088) (flag c.limitLan.toBitVec) ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 40 ∧
    ∀ r : BitVec 5, 19 ≤ r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [lan,run_cons,load _ 144 c.limitLan.toBitVec (by exact h.config.loaded.limitLan) (by exact rights.read 144 (by decide)),
    two,compare_flag,run_cons,store_word _ .x9 2088 (by exact rights.write 2088 (by decide)),
    run_cons,move_effect,address_effect]
  refine ⟨?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp (config := {decide := true}) [State.advancePC,State.setPState,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  · intro r hr
    have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    have h9 : r ≠ 9#5 := by bv_omega
    simp [State.setPState,State.advancePC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,h0,h1,h9]


theorem layout_limits : limits = setup ++ subnets ++ lan := rfl

theorem limits_effect (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    Limited s (runDecoded limits s) c := by
  rw [layout_limits,run_append,run_append]
  let p := s.readReg64 .x20
  let t := runDecoded setup s
  let u := runDecoded subnets t
  obtain ⟨tpc,tl,ts,tm,tr⟩ := setup_effect s h rights
  have t19 : t.readReg64 .x19 = s.readReg64 .x19 := tr 19 (by decide)
  have t20 : t.readReg64 .x20 = s.readReg64 .x20 := tr 20 (by decide)
  have ti : LimitInput t.mem (t.readReg64 .x19) (t.readReg64 .x20) c := by
    rw [t19,t20,show t.mem = _ from tm]
    exact h.afterTable
  have ta : Access t.mem (t.readReg64 .x19) (t.readReg64 .x20) := by
    rw [t19,t20,show t.mem = _ from tm]
    exact ((rights.store (p+104) c.seq.toBitVec).store (p+2056) c.bucketLimit.toBitVec).store
      (p+2064) c.tableLimit.toBitVec
  obtain ⟨upc,ul,us,um,ur⟩ := subnets_effect t ti ta
  have u19 : u.readReg64 .x19 = s.readReg64 .x19 := (ur 19 (by decide)).trans t19
  have u20 : u.readReg64 .x20 = s.readReg64 .x20 := (ur 20 (by decide)).trans t20
  have uMem : u.mem = throughIPv6 s.mem p c := by
    rw [show u.mem = _ from um,t20,show t.mem = _ from tm]
    rfl
  have ui : LimitInput u.mem (u.readReg64 .x19) (u.readReg64 .x20) c := by
    rw [u19,u20,uMem]
    exact h.afterIPv6
  have ua : Access u.mem (u.readReg64 .x19) (u.readReg64 .x20) := by
    rw [u19,u20,uMem]
    rw [t19,t20,show t.mem = _ from tm] at ta
    exact (ta.store (p+2072) (clamp c.subnet4.toBitVec 32)).store (p+2080) (clamp c.subnet6.toBitVec 128)
  obtain ⟨pc,live,stack,mem,dst,entropy,kept⟩ := lan_effect u ui ua
  refine ⟨?_,live.trans (ul.trans tl),stack.trans (us.trans ts),?_,dst.trans u20,?_,?_⟩
  · change (runDecoded lan u).pc = _
    rw [pc,show u.pc = _ from upc,show t.pc = _ from tpc]
    simp [BitVec.add_assoc]
  · rw [uMem,u20] at mem
    simpa only [p,throughIPv6,throughIPv4,throughTable,throughBucket,throughSeq,limitStores] using mem
  · rw [u19] at entropy
    exact entropy
  · exact fun r hr => (kept r hr).trans ((ur r hr).trans (tr r hr))

end Discv5.Init.ARM64
