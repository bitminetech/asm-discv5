import ImportedProofs.Secp256k1PointAffine.RISCV64.Functional
import Proofs.P256ModPow.RISCVPublicCall

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute projectAll public_fragment observations observations_append)

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  sp : a.reg 2 = b.reg 2
  destination : a.reg 10 = b.reg 10
  source : a.reg 11 = b.reg 11
  link : a.reg 1 = b.reg 1

private theorem entry_public_cert :
    ((projectAll entry).bind fun ops => publicPath ops [0, 2, 10, 11]).isSome = true := by
  decide +kernel

private theorem entry_public {a b : CPU} (same : SamePublic a b) :
    observations (entry ++ [powerCall]) a = observations (entry ++ [powerCall]) b := by
  obtain ⟨next, cert⟩ := Option.isSome_iff_exists.mp entry_public_cert
  have initial : PublicFlow [0, 2, 10, 11] a b := by
    refine ⟨same.pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact same.sp
    · exact same.destination
    · exact same.source
  have both := public_fragment initial cert
  rw [observations_append, observations_append, both.1]
  change _ ++ [[Access.fetch (execute entry a).pc 4]] =
    _ ++ [[Access.fetch (execute entry b).pc 4]]
  rw [both.2.pc]

private theorem invocation_cast {a b : Addr} (h : a = b) (c : Crypto.P256.ModPow.RISCV64.Invocation b) :
    let d : Crypto.P256.ModPow.RISCV64.Invocation a := h.symm ▸ c
    d.cpu = c.cpu ∧ d.trace = c.trace := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem power_public_same_base {a b : CPU} (ca : WrapperEntry a) (cb : WrapperEntry b)
    (same : SamePublic a b) : (powerInvocation ca).trace = (powerInvocation cb).trace := by
  let ia := powerInvocation ca
  let ib := powerInvocation cb
  have e := power_entry a
  have f := power_entry b
  have acpu := powerInvocation_cpu ca
  have bcpu := powerInvocation_cpu cb
  have base := congrArg powBase same.pc
  let rebase : Crypto.P256.ModPow.RISCV64.Invocation (powBase a.pc) := base.symm ▸ ib
  obtain ⟨cpu, trace⟩ : rebase.cpu = ib.cpu ∧ rebase.trace = ib.trace := invocation_cast base ib
  have arg : PublicFlow Crypto.P256.ModPow.RISCV64.entryPublic ia.cpu rebase.cpu := by
    refine ⟨?_, ?_⟩
    · exact ia.pc.trans (by rw [cpu, ib.pc, base])
    · intro r h
      change r ∈ ([0, 2, 10, 11, 12, 13] : List Reg) at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rw [cpu, acpu, bcpu, powerView_reg, powerView_reg]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
      · rw [e.stack, f.stack, same.sp]
      · rw [e.destination, f.destination, same.sp]
      · rw [e.z, f.z, same.source]
      · rw [e.exponent, f.exponent, same.pc]
      · rw [e.modulus, f.modulus, same.pc]
  have exponent : Crypto.P256.ModPow.RISCV64.initialExponent ia.cpu =
      Crypto.P256.ModPow.RISCV64.initialExponent rebase.cpu := by
    rw [cpu, acpu, bcpu, power_exponent_value ca, power_exponent_value cb]
  have link : ia.cpu.reg 1 = rebase.cpu.reg 1 := by
    rw [cpu, acpu, bcpu, powerView_reg, powerView_reg, e.link, f.link, same.pc]
  exact (Crypto.P256.ModPow.RISCV64.Invocation.public_trace ⟨arg, exponent, link⟩).trans trace

private theorem product_setup_cert (site : ProductSite) :
    ((projectAll site.prepare).bind fun ops => publicPath ops [0, 2, 9, 18, 27]).isSome = true := by
  cases site <;> decide +kernel

private theorem product_public {a b s t : CPU} (site : ProductSite) (same : SamePublic a b)
    (pa : Pointers a s) (pb : Pointers b t) (sa : s.pc = a.pc + BitVec.ofNat 64 site.startOffset)
    (sb : t.pc = b.pc + BitVec.ofNat 64 site.startOffset) : site.trace s = site.trace t := by
  have e := site.call_effect s sa
  have f := site.call_effect t sb
  have pcs : s.pc = t.pc := by rw [sa, sb, same.pc]
  have stock : s.reg 2 = t.reg 2 := by rw [pa.sp, pb.sp, same.sp]
  have xy : s.reg 9 = t.reg 9 := by rw [pa.xy, pb.xy, same.destination]
  have point : s.reg 18 = t.reg 18 := by rw [pa.point, pb.point, same.source]
  have table : s.reg 27 = t.reg 27 := by
    rw [pa.table, pb.table]
    change a.pc + 0x7a8#64 = b.pc + 0x7a8#64
    rw [same.pc]
  obtain ⟨next, cert⟩ := Option.isSome_iff_exists.mp (product_setup_cert site)
  have before : PublicFlow [0, 2, 9, 18, 27] s t := by
    refine ⟨pcs, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact stock
    · exact xy
    · exact point
    · exact table
  have setup := public_fragment before cert
  have args : PublicFlow Crypto.P256.ModMul.RISCV64.initialRegisters (site.callee s) (site.callee t) := by
    refine ⟨by rw [e.pc, f.pc, same.pc], ?_⟩
    intro reg listed
    change reg ∈ ([1, 2, 10, 11, 12, 13] : List Reg) at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e.link, f.link, same.pc]
    · rw [e.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        f.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide), stock]
    · rw [e.destination, f.destination, xy]
    · rw [e.lhs, f.lhs, xy, point]
    · rw [e.rhs, f.rhs, stock]
    · rw [e.table, f.table, table]
  unfold ProductSite.trace ProductSite.ops
  rw [observations_append, observations_append, setup.1, Crypto.P256.ModMul.RISCV64.public_trace args]
  change _ ++ [[Access.fetch (execute site.prepare s).pc 4]] ++ _ =
    _ ++ [[Access.fetch (execute site.prepare t).pc 4]] ++ _
  rw [setup.2.pc]

private def returnPrefix : List Op := leave.take (leave.length - 1)

private theorem return_shape : leave = returnPrefix ++ [scalar .ret 2] := by decide +kernel

private theorem return_cert :
    ((projectAll returnPrefix).bind fun ops => publicPath ops [2]).isSome = true := by decide +kernel

private theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leave s = observations leave t := by
  obtain ⟨next, cert⟩ := Option.isSome_iff_exists.mp return_cert
  have same : PublicFlow [2] s t := by
    refine ⟨pc, ?_⟩
    intro reg h
    have eq : reg = 2 := by simpa using h
    rw [eq, sp]
  have prefixSame := public_fragment same cert
  rw [return_shape, observations_append, observations_append, prefixSame.1]
  change _ ++ [[Access.fetch (execute returnPrefix s).pc 2]] =
    _ ++ [[Access.fetch (execute returnPrefix t).pc 2]]
  rw [prefixSame.2.pc]

theorem Sequence.public_trace {a b : CPU} {xs : Sequence a} {ys : Sequence b}
    (ca : WrapperEntry a) (cb : WrapperEntry b) (x : xs.Pointers) (y : ys.Pointers)
    (same : SamePublic a b) : xs.trace ca = ys.trace cb := by
  have pc : xs.yDecoded.pc = ys.yDecoded.pc := by rw [x.yDecoded.1, y.yDecoded.1, same.pc]
  have sp : xs.yDecoded.reg 2 = ys.yDecoded.reg 2 := by rw [x.yDecoded.2.sp, y.yDecoded.2.sp, same.sp]
  unfold Sequence.trace
  rw [entry_public same, power_public_same_base ca cb same,
    product_public .xProduct same x.inverted.2 y.inverted.2 x.inverted.1 y.inverted.1,
    product_public .xDecode same x.xScaled.2 y.xScaled.2 x.xScaled.1 y.xScaled.1,
    product_public .yProduct same x.xDecoded.2 y.xDecoded.2 x.xDecoded.1 y.xDecoded.1,
    product_public .yDecode same x.yScaled.2 y.yScaled.2 x.yScaled.1 y.yScaled.1, leave_public pc sp]

end Discv5.Imported.Secp256k1PointAffine.RISCV64
