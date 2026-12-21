import ImportedProofs.Secp256k1Sign.InitMemoryEventsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (execute_append)

def limitsTrace (pc q p : Val) :=
  let d := p + 2056
  linear pc setup
    [[⟨false,q+32,8⟩],[⟨true,p+104,8⟩],[],[⟨false,q+112,8⟩],
     [⟨true,d+0,8⟩],[⟨false,q+120,8⟩],[⟨true,d+8,8⟩]] ++
  linear (pc+30) (capOps 128 32 16)
    [[⟨false,q+128,8⟩],[],[],[],[⟨true,d+16,8⟩]] ++
  linear (pc+30+23) (capOps 136 128 24)
    [[⟨false,q+136,8⟩],[],[],[],[⟨true,d+24,8⟩]] ++
  linear (pc+30+23+23) lan [[⟨false,q+144,8⟩],[⟨true,d+32,1⟩],[],[]]

theorem limits_events (s : Cpu) {c : Config}
    (h : LimitInput (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) c)
    (live : s.ms = none) :
    trace limits s = limitsTrace s.rip (s.regs.get .rbx) (s.regs.get .rbp) := by
  let t := execute setup s
  let u := execute (capOps 128 32 16) t
  let v := execute (capOps 136 128 24) u
  obtain ⟨tpc,tl,tf,tm,td,tr⟩ := setup_effect s h live
  have tx : t.regs.get .rbx = s.regs.get .rbx := tr .rbx (by decide) (by decide)
  have ld4 : (byteView t.mem).read64 (t.regs.get .rbx + 128) = c.subnet4.toBitVec := by
    rw [tx,show byteView t.mem = _ from tm]
    exact h.afterTable.config.loaded.subnet4
  obtain ⟨upc,ul,uf,um,ur⟩ := cap_effect t 128 32 16 _ tl ld4 rfl
  have ud : u.regs.get .rdi = s.regs.get .rbp + 2056 := (ur .rdi (by decide) (by decide)).trans td
  have ux : u.regs.get .rbx = s.regs.get .rbx := (ur .rbx (by decide) (by decide)).trans tx
  have uMem : byteView u.mem = throughIPv4 (byteView s.mem) (s.regs.get .rbp) c := by
    rw [show byteView u.mem = _ from um,show byteView t.mem = _ from tm,
      show t.regs.get .rdi = _ from td,BitVec.add_assoc]
    rfl
  have ld6 : (byteView u.mem).read64 (u.regs.get .rbx + 136) = c.subnet6.toBitVec := by
    rw [ux,uMem]
    exact h.afterIPv4.config.loaded.subnet6
  obtain ⟨vpc,vl,vf,vm,vr⟩ := cap_effect u 136 128 24 _ ul ld6 rfl
  have vd : v.regs.get .rdi = s.regs.get .rbp + 2056 := (vr .rdi (by decide) (by decide)).trans ud
  have vx : v.regs.get .rbx = s.regs.get .rbx := (vr .rbx (by decide) (by decide)).trans ux
  rw [layout_limits,trace_append,trace_append,trace_append,execute_append,execute_append]
  change parentTrace setup s ++ parentTrace (capOps 128 32 16) t ++
    parentTrace (capOps 136 128 24) u ++ trace lan v = _
  rw [setup_events s live,capOps_events t _ _ _ tl,capOps_events u _ _ _ ul,lan_events v vl,
    vx,vd,ux,ud,tx,show t.regs.get .rdi = _ from td,show v.rip = _ from vpc,
    show u.rip = _ from upc,show t.rip = _ from tpc]
  rfl

def identityTrace (pc q p : Val) :=
  linear pc timers [[⟨false,q+72,8⟩],[⟨true,p+152,8⟩],[],[⟨true,p+160,8⟩]] ++
    linear (pc+24) identityArgs []

theorem identity_events (s : Cpu) {c : Config}
    (h : Slice (byteView s.mem) (s.regs.get .rbx) 152 c.byte) (live : s.ms = none) :
    parentTrace (timers ++ identityArgs) s =
      identityTrace s.rip (s.regs.get .rbx) (s.regs.get .rbp) := by
  have clock := clock_effect s h.loaded live
  rw [parent_append,timers_events s live,identityArgs_events _ clock.2.1,clock.1]
  rfl

end Discv5.Init.X86_64
