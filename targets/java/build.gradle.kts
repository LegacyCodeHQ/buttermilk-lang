// buttermilk-java, the Java target (notebook: targets/java).
plugins {
    application
}

repositories {
    mavenCentral()
}

dependencies {
    implementation("com.fasterxml.jackson.core:jackson-databind:2.23.1")
    testImplementation(platform("org.junit:junit-bom:5.14.5"))
    testImplementation("org.junit.jupiter:junit-jupiter")
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

java {
    toolchain {
        languageVersion = JavaLanguageVersion.of(21)
    }
}

tasks.withType<JavaCompile>().configureEach {
    options.compilerArgs.addAll(listOf("-Xlint:all", "-Werror"))
}

application {
    mainClass = "buttermilk.ButtermilkJava"
}

tasks.test {
    useJUnitPlatform()
}

tasks.register<Jar>("releaseJar") {
    archiveFileName = "buttermilk-java-release.jar"
    duplicatesStrategy = DuplicatesStrategy.EXCLUDE
    manifest {
        attributes("Main-Class" to application.mainClass.get(), "Multi-Release" to "true")
    }
    from(sourceSets.main.get().output)
    from(rootProject.file("../../LICENSE"))
    from(rootProject.file("../INSTALL.md")) { rename { "README.md" } }

    for (dependency in configurations.runtimeClasspath.get()) {
        from(zipTree(dependency)) {
            exclude("META-INF/MANIFEST.MF", "META-INF/LICENSE*", "META-INF/NOTICE*",
                    "META-INF/*.SF", "META-INF/*.RSA", "META-INF/*.DSA", "**/module-info.class")
        }
        from(zipTree(dependency)) {
            include("META-INF/LICENSE*", "META-INF/NOTICE*")
            into("third-party/${dependency.nameWithoutExtension}")
        }
    }
}
