import ImportedProofs.Secp256k1Sign.InitLimitEventsARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000

open Crypto.Poly1305.ARM64 (run_append)

def limitsTrace (pc sp q p : Address) :=
  linear pc sp (setupData q p) ++ linear (pc+20) sp (subnetsData q p) ++
    linear (pc+20+36) sp (lanData q p)

theorem limits_events (s : State) {c : Config}
    (h : LimitInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) c)
    (rights : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    decodedEvents limits s = limitsTrace s.pc s.sp (s.readReg64 .x19) (s.readReg64 .x20) := by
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
  rw [layout_limits,decodedEvents_append,decodedEvents_append,run_append,
    setup_events s h rights,subnets_events t ti ta,lan_events u ui ua]
  change linear _ _ _ ++ linear t.pc t.sp (subnetsData (t.readReg64 .x19) (t.readReg64 .x20)) ++
    linear u.pc u.sp (lanData (u.readReg64 .x19) (u.readReg64 .x20)) = _
  rw [u19,u20,t19,t20,show u.pc = _ from upc,show u.sp = _ from us,
    show t.pc = _ from tpc,show t.sp = _ from ts]
  rfl

def timerData (q p : Address) : List (List DataAccess) :=
  [[⟨false,q+72,8⟩],[⟨true,p+152,8⟩],[],[⟨true,p+160,8⟩]]

def identityTrace (pc sp q p : Address) :=
  linear pc sp (timerData q p) ++ linear (pc+16) sp [[],[],[],[],[]]

theorem timers_events (s : State)
    (a : Access s.mem (s.readReg64 .x19) (s.readReg64 .x20)) :
    decodedEvents (timers ++ identityArgs) s =
      identityTrace s.pc s.sp (s.readReg64 .x19) (s.readReg64 .x20) := by
  have ld : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 72)] s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x19 + 72))).advancePC :=
    read_word s 9 19 72 (by decide) (a.read 72 (by decide))
  have next := (a.store (s.readReg64 .x20 + 152) (s.mem.read64 (s.readReg64 .x19 + 72))).write 160 (by decide)
  rw [timers,List.cons_append,List.cons_append,List.cons_append,List.cons_append,List.nil_append,
    event_cons,ld,event_cons,store_word _ .x9 152 (by exact a.write 152 (by decide)),
    event_cons,address_effect,event_cons,store_word _ .x9 160 (by exact next),identityArgs_events]
  have pc : s.pc + 4 + 4 + 4 + 4 = s.pc + 16 := by simp [BitVec.add_assoc]
  rw [identityTrace,← pc]
  rfl

end Discv5.Init.ARM64
