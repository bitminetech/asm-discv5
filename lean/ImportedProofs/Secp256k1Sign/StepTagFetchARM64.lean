import ImportedProofs.Secp256k1Sign.StepFieldFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


theorem endpoint_fragment (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base+280)
    (r24 : s.mem.canRead (position s+24) 8 = true)
    (r16 : s.mem.canRead (position s+16) 8 = true) :
    Fragment l base s (endpointPath (s.mem.read64 (position s+24)) (s.mem.read64 (position s+16))) := by
  have finish (t : State) (atPort : t.pc = base+300) (k : Guarded s t) :
      Fragment l base t (portPath (s.mem.read64 (position s+16))) := by
    have h := port_fragment l t base atPort (by rw [k.position,k.memory]; exact r16)
    rw [k.memory,k.position] at h
    exact h
  have init := Fragment.atIndex (base := base) l 70 endpointV4 rfl (by decide +kernel) pc
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc r24
  unfold endpointPath
  split
  next four =>
    rw [if_pos four] at a
    exact init.append (finish _ a g)
  next four =>
    rw [if_neg four] at a
    have pair := init.extend 73 endpointV6 rfl (by decide +kernel) a
    split
    · exact pair
    next six =>
      obtain ⟨b,h⟩ := endpointV6_effect _ base a
      rw [f,if_neg six] at b
      apply pair.append
      rw [run_append]
      exact finish _ b (g.trans h)

theorem fields_fragment (l : LinkLayout) (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t))
    (fits : t.minimum ≤ (s.readReg64 .x10).toNat)
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Fragment l base s (fieldPath s.mem.read64 (position s) (s.readReg64 .x10) t) := by
  cases t with
  | datagram =>
    exact packet_fragment l s base pc (read 48 fits (by decide))
      (read 24 (le_trans (by decide : 32 ≤ 56) fits) (by decide))
  | addNode => exact node_fragment l s base pc (read 16 fits (by decide))
  | lookup => exact .atIndex l 65 (finishSimple .lookup) rfl (by decide +kernel) pc
  | endpoint =>
    have enough : 48 ≤ (s.readReg64 .x10).toNat := fits
    exact endpoint_fragment l s base pc (read 24 (by omega) (by decide)) (read 16 (by omega) (by decide))
  | entry =>
    have enough : 48 ≤ (s.readReg64 .x10).toNat := fits
    exact entry_fragment l s base pc (read 16 (by omega) (by decide)) (read 40 fits (by decide))
  | opened => exact .atIndex l 104 (finishSimple .opened) rfl (by decide +kernel) pc

theorem tagged_fragment (l : LinkLayout) (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Fragment l base s (taggedPath s.mem.read64 (position s) (s.readReg64 .x10) t) := by
  have first : Fragment l base s (minimumCode t) :=
    .atIndex l (bodyOffset (some t) / 4) _ (minimum_decoded l t)
      (by cases t <;> decide +kernel) (by cases t <;> exact pc)
  rw [taggedPath]
  split
  · exact first
  next small =>
    obtain ⟨ip,r,sp,status,m⟩ := minimum_effect s base t pc
    rw [if_neg small] at ip
    have g := Guarded.of_regs status sp m r
    have h := fields_fragment l _ base t ip (by rw [g.size]; exact Nat.le_of_not_lt small)
      (by rw [g.size,g.memory,g.position]; exact read)
    rw [g.memory,g.position,g.size] at h
    exact first.append h

end Discv5.Step.ARM64
